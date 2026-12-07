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

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2101_00757.StateSpaceModel

/-!
# Gaussian Differential Entropy and Shannon Mutual Information for the Kalman Filter

This module formalizes multivariate Gaussian differential entropy via
`InformationTheory.multivariateDiffEntropy`, Shannon mutual information of jointly Gaussian random
vectors via `InformationTheory.mutualInfo` and `InformationTheory.mutualInfoRV`, the
entropy-reduction and Schur-complement identities for the discrete-time state-space model
`(X_k, Z_k)`, and global maximization of the Kalman filter mutual information uniquely at
`kalmanGain P H R` from Luo, Hu, and Guo, *Kalman Filter from the Mutual Information Perspective*
(`arXiv:2101.00757v1`, Section 2).

## Main declarations

* `gaussianEntropy`, `gaussianEntropy_def`, `coe_gaussianEntropy_eq_multivariateDiffEntropy`,
  `gaussianEntropy_eq_half_log`, `gaussianEntropy_eq_add_log_det`, `gaussianEntropy_of_not_posDef`:
  multivariate Gaussian differential entropy realized via
  `InformationTheory.multivariateDiffEntropy`.
* `gaussianMutualInfo`, `gaussianMutualInfo_def`, `gaussianMutualInfo_eq_neg_half_log`,
  `gaussianMutualInfo_eq_half_log`: joint Gaussian Shannon mutual information
  `I(X, Y) = H(X) + H(Y) - H(X, Y)` and determinant ratio identities (`\label{MI_1_1}`).
* `gaussianMutualInfo_eq_schur₁₁`, `gaussianMutualInfo_eq_schur₂₂`: Schur complement
  representations (`\label{matrix_equality}`).
* `gaussianMutualInfo_nonneg`, `gaussianMutualInfo_eq_zero_iff`: nonnegativity of Gaussian mutual
  information and characterization of zero mutual information via vanishing cross-covariance.
* `toReal_mutualInfo_multivariateGaussian`, `mutualInfo_multivariateGaussian`,
  `mutualInfoRV_eq_gaussianMutualInfo`: identification of `gaussianMutualInfo` with
  measure-theoretic `InformationTheory.mutualInfo` and `InformationTheory.mutualInfoRV`.
* `kalmanMutualInfo`, `kalmanMutualInfo_def`, `kalmanMutualInfo_eq_entropy_sub`,
  `coe_kalmanMutualInfo_eq_multivariateDiffEntropy_sub`,
  `jointStateMeasurementMutualInfo_eq_kalman`, `mutualInfoRV_state_measurement_eq_kalman`:
  gain-parameterized Kalman filter mutual information (`\label{MI_KF}`).
* `kalmanMutualInfo_le_kalmanGain`, `kalmanMutualInfo_eq_iff`: global maximization of Shannon
  mutual information uniquely at `kalmanGain P H R` (`\label{Kalman_filter_gain}`).

## Source correspondence

* Equations `(\ref{joint_PDF})`, `(\ref{MI_1_1})`, `(\ref{matrix_equality})`, `(\ref{MI_KF})`,
  and `(\ref{Kalman_filter_gain})` in `ref.tex`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

namespace Papers.arxiv_2101_00757

section GaussianShannonEntropy

/-- Differential entropy `H(X) = (1 / 2) * log ((2 * π * e) ^ d * det S)` of a multivariate
Gaussian distribution with covariance matrix `S`, defined via
`InformationTheory.multivariateDiffEntropy` on `ProbabilityTheory.multivariateGaussian 0 S`
(`\label{MI_1_1}`). -/
noncomputable def gaussianEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : ℝ :=
  (InformationTheory.multivariateDiffEntropy
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S)).toReal

lemma gaussianEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    gaussianEntropy S =
      (InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S)).toReal := by
  unfold gaussianEntropy; rfl

/-- Translation invariance and `EReal` identification of `gaussianEntropy S` with
`InformationTheory.multivariateDiffEntropy (ProbabilityTheory.multivariateGaussian m S)` for any
mean `m` and positive definite covariance `S`. -/
theorem coe_gaussianEntropy_eq_multivariateDiffEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (gaussianEntropy S : EReal) =
      InformationTheory.multivariateDiffEntropy (ProbabilityTheory.multivariateGaussian m S) := by
  rw [gaussianEntropy_def,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log
      (0 : EuclideanSpace ℝ ι) hS,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS]
  rfl

/-- Combined determinant formula `gaussianEntropy S = (1 / 2) * log ((2 * π * e) ^ d * det S)`
for a positive definite covariance matrix `S` (`\label{MI_1_1}`). -/
theorem gaussianEntropy_eq_half_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianEntropy S =
      (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) := by
  rw [gaussianEntropy_def,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log
      (0 : EuclideanSpace ℝ ι) hS,
    EReal.toReal_coe]
  norm_num

/-- Expanded form of Gaussian differential entropy for a positive definite covariance matrix:
`gaussianEntropy S = (d / 2) * (log (2 * π) + 1) + (1 / 2) * log (det S)`. -/
theorem gaussianEntropy_eq_add_log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianEntropy S =
      (Fintype.card ι : ℝ) / 2 * (Real.log (2 * Real.pi) + 1) + (1 / 2 : ℝ) * Real.log S.det := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbase : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [gaussianEntropy_eq_half_log hS,
    Real.log_mul (pow_ne_zero (Fintype.card ι) hbase.ne') hS.det_pos.ne',
    Real.log_pow, Real.log_mul h2pi.ne' (Real.exp_ne_zero 1), Real.log_exp]
  ring

/-- When `S` is not positive definite, `multivariateGaussian 0 S` is singular with respect to
Lebesgue measure (`multivariateDiffEntropy = ⊥`), so `gaussianEntropy S = 0`. -/
theorem gaussianEntropy_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    gaussianEntropy S = 0 := by
  rw [gaussianEntropy_def,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian_of_not_posDef
      (0 : EuclideanSpace ℝ ι) hS]
  rfl

/-- Joint Gaussian Shannon mutual information `I(X, Y) = H(X) + H(Y) - H(X, Y)`
(`\label{MI_1_1}`). -/
noncomputable def gaussianMutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Sxx : Matrix ι ι ℝ) (Syy : Matrix κ κ ℝ) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  gaussianEntropy Sxx + gaussianEntropy Syy - gaussianEntropy S

lemma gaussianMutualInfo_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Sxx : Matrix ι ι ℝ) (Syy : Matrix κ κ ℝ) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    gaussianMutualInfo Sxx Syy S =
      gaussianEntropy Sxx + gaussianEntropy Syy - gaussianEntropy S := by
  unfold gaussianMutualInfo; rfl

/-- Determinant ratio identity `I(X, Y) = -(1 / 2) * log (det S / (det Sxx * det Syy))`
for a joint Gaussian distribution (`\label{MI_1_1}`). -/
theorem gaussianMutualInfo_eq_neg_half_log {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hxx : Sxx.PosDef) (hyy : Syy.PosDef) (hS : S.PosDef) :
    gaussianMutualInfo Sxx Syy S =
      -(1 / 2 : ℝ) * Real.log (S.det / (Sxx.det * Syy.det)) := by
  have hxx_pos : 0 < Sxx.det := hxx.det_pos
  have hyy_pos : 0 < Syy.det := hyy.det_pos
  have hS_pos : 0 < S.det := hS.det_pos
  rw [gaussianMutualInfo_def,
    gaussianEntropy_eq_add_log_det hxx,
    gaussianEntropy_eq_add_log_det hyy,
    gaussianEntropy_eq_add_log_det hS,
    Fintype.card_sum, Nat.cast_add,
    Real.log_div hS_pos.ne' (mul_pos hxx_pos hyy_pos).ne',
    Real.log_mul hxx_pos.ne' hyy_pos.ne']
  ring

/-- Positive determinant ratio form `I(X, Y) = (1 / 2) * log ((det Sxx * det Syy) / det S)`
(`\label{MI_1_1}`). -/
theorem gaussianMutualInfo_eq_half_log {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hxx : Sxx.PosDef) (hyy : Syy.PosDef) (hS : S.PosDef) :
    gaussianMutualInfo Sxx Syy S =
      (1 / 2 : ℝ) * Real.log ((Sxx.det * Syy.det) / S.det) := by
  rw [gaussianMutualInfo_eq_neg_half_log hxx hyy hS,
    Real.log_div (mul_pos hxx.det_pos hyy.det_pos).ne' hS.det_pos.ne',
    Real.log_div hS.det_pos.ne' (mul_pos hxx.det_pos hyy.det_pos).ne']
  ring

/-- Schur complement formula `I(X, Y) = (1 / 2) * log (det Syy / det (Syy - Syx Sxx⁻¹ Sxy))`
(`\label{matrix_equality}`). -/
theorem gaussianMutualInfo_eq_schur₁₁ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ} {Syx : Matrix κ ι ℝ} {Syy : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Syx Syy).PosDef) :
    gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Syx Syy) =
      (1 / 2 : ℝ) * Real.log (Syy.det / (schurComplement₁₁ Sxx Sxy Syx Syy).det) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  rw [gaussianMutualInfo_eq_half_log hxx hyy hS,
    det_fromBlocks_eq_schur₁₁ hxx Sxy Syx Syy,
    mul_div_mul_left _ _ hxx.det_pos.ne']

/-- Schur complement formula `I(X, Y) = (1 / 2) * log (det Sxx / det (Sxx - Sxy Syy⁻¹ Syx))`
(`\label{matrix_equality}`). -/
theorem gaussianMutualInfo_eq_schur₂₂ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ} {Syx : Matrix κ ι ℝ} {Syy : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Syx Syy).PosDef) :
    gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Syx Syy) =
      (1 / 2 : ℝ) * Real.log (Sxx.det / (schurComplement₂₂ Sxx Sxy Syx Syy).det) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  rw [gaussianMutualInfo_eq_half_log hxx hyy hS,
    det_fromBlocks_eq_schur₂₂ Sxx Sxy Syx hyy,
    mul_comm Sxx.det Syy.det, mul_div_mul_left _ _ hyy.det_pos.ne']

/-- Nonnegativity of joint Gaussian Shannon mutual information: `0 ≤ I(X, Y)`. -/
theorem gaussianMutualInfo_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    0 ≤ gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  rw [gaussianMutualInfo_eq_half_log hxx hyy hS]
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [one_le_div hS.det_pos]
  exact det_fromBlocks_posDef_le_mul hS

/-- Joint Gaussian Shannon mutual information vanishes if and only if the cross-covariance
matrix `Sxy = 0`. -/
theorem gaussianMutualInfo_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy) = 0 ↔ Sxy = 0 := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  have hpos_num : 0 < Sxx.det * Syy.det := mul_pos hxx.det_pos hyy.det_pos
  rw [gaussianMutualInfo_eq_half_log hxx hyy hS, mul_eq_zero,
    or_iff_right (by norm_num), Real.log_eq_zero]
  have hratio_pos : 0 < (Sxx.det * Syy.det) / (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).det :=
    div_pos hpos_num hS.det_pos
  have hratio_ne_neg : (Sxx.det * Syy.det) / (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).det ≠ -1 := by
    linarith
  have hratio_ne_zero : (Sxx.det * Syy.det) / (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).det ≠ 0 :=
    hratio_pos.ne'
  simp only [hratio_ne_zero, hratio_ne_neg, false_or, or_false,
    div_eq_one_iff_eq hS.det_pos.ne']
  rw [eq_comm]
  exact det_fromBlocks_posDef_eq_mul_iff hS

end GaussianShannonEntropy

section JointGaussianMutualInfoMeasure

private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosDef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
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
    have hw_eq : Sum.elim u v = w := by ext z; cases z <;> rfl
    rw [← hw_eq]
    have hquad : Sum.elim u v ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ Sum.elim u v) =
        u ⬝ᵥ (S₁ *ᵥ u) + v ⬝ᵥ (S₂ *ᵥ v) := by
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hquad]
    have hq1 : 0 ≤ u ⬝ᵥ (S₁ *ᵥ u) := by simpa using hS₁.posSemidef.re_dotProduct_nonneg u
    have hq2 : 0 ≤ v ⬝ᵥ (S₂ *ᵥ v) := by simpa using hS₂.posSemidef.re_dotProduct_nonneg v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv0
        apply hw
        ext z; cases z with
        | inl i => exact congrFun hu i
        | inr j => exact congrFun hv0 j
      have hpos := hS₂.dotProduct_mulVec_pos hv
      simp only [star_trivial] at hpos
      linarith
    · have hpos := hS₁.dotProduct_mulVec_pos hu
      simp only [star_trivial] at hpos
      linarith

private lemma klDiv_map_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : E ≃L[ℝ] F) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.continuous.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.continuous.measurable
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at h
  have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
  rwa [hid, Measure.map_id, Measure.map_id] at h

private lemma klDiv_jointGaussian_eq_klDiv_indep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    InformationTheory.mutualInfo
        ((ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)).map
          EuclideanSpace.sumEquivProd) =
      InformationTheory.klDiv
        (ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy))
        (ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx 0 0 Syy)) := by
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sxx 0 0 Syy
  let μ : Measure (EuclideanSpace ℝ (ι ⊕ κ)) := ProbabilityTheory.multivariateGaussian m S
  let μ₀ : Measure (EuclideanSpace ℝ (ι ⊕ κ)) := ProbabilityTheory.multivariateGaussian m S₀
  let m₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦ m.ofLp (Sum.inl i)
  let m₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j : κ ↦ m.ofLp (Sum.inr j)
  have hS₀ : S₀.PosDef := posDef_fromBlocks_diag
    (posDef_topLeft_of_fromBlocks hS) (posDef_bottomRight_of_fromBlocks hS)
  have hfst : (μ.map EuclideanSpace.sumEquivProd).fst =
      ProbabilityTheory.multivariateGaussian m₁ Sxx := by
    rw [Measure.fst,
      Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable]
    have hc :=
      TauCeti.Probability.map_comp_multivariateGaussian m hS.posSemidef (Sum.inl : ι → ι ⊕ κ)
    have hS1 : S.submatrix Sum.inl Sum.inl = Sxx := by ext i j; rfl
    rw [hS1] at hc
    exact hc
  have hsnd : (μ.map EuclideanSpace.sumEquivProd).snd =
      ProbabilityTheory.multivariateGaussian m₂ Syy := by
    rw [Measure.snd,
      Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable]
    have hc :=
      TauCeti.Probability.map_comp_multivariateGaussian m hS.posSemidef (Sum.inr : κ → ι ⊕ κ)
    have hS2 : S.submatrix Sum.inr Sum.inr = Syy := by ext i j; rfl
    rw [hS2] at hc
    exact hc
  have hμ₀_prod : μ₀.map EuclideanSpace.sumEquivProd =
      (ProbabilityTheory.multivariateGaussian m₁ Sxx).prod
        (ProbabilityTheory.multivariateGaussian m₂ Syy) := by
    have hind : IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2) μ₀ :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hS₀.posSemidef).mpr rfl
    have hl1 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
        (ProbabilityTheory.multivariateGaussian m₁ Sxx) μ₀ := by
      refine ⟨by fun_prop, ?_⟩
      have hc :=
        TauCeti.Probability.map_comp_multivariateGaussian m hS₀.posSemidef (Sum.inl : ι → ι ⊕ κ)
      have hS1 : S₀.submatrix Sum.inl Sum.inl = Sxx := by ext i j; rfl
      rw [hS1] at hc
      exact hc
    have hl2 : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).2)
        (ProbabilityTheory.multivariateGaussian m₂ Syy) μ₀ := by
      refine ⟨by fun_prop, ?_⟩
      have hc :=
        TauCeti.Probability.map_comp_multivariateGaussian m hS₀.posSemidef (Sum.inr : κ → ι ⊕ κ)
      have hS2 : S₀.submatrix Sum.inr Sum.inr = Syy := by ext i j; rfl
      rw [hS2] at hc
      exact hc
    exact (hind.hasLaw_prod hl1 hl2).map_eq
  rw [InformationTheory.mutualInfo_def, hfst, hsnd, ← hμ₀_prod]
  exact klDiv_map_continuousLinearEquiv μ μ₀ EuclideanSpace.sumEquivProd

/-- Measure-theoretic identification (`ℝ`-valued): the `InformationTheory.mutualInfo` of a joint
nondegenerate Gaussian measure on `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` equals
`gaussianMutualInfo Sxx Syy S` (`\label{MI_1_1}`). -/
theorem toReal_mutualInfo_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    (InformationTheory.mutualInfo
      ((ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)).map
        EuclideanSpace.sumEquivProd)).toReal =
      gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sxx 0 0 Syy
  have hS₀ : S₀.PosDef := posDef_fromBlocks_diag hxx hyy
  have hdet₀ : S₀.det = Sxx.det * Syy.det := Matrix.det_fromBlocks_zero₁₂ Sxx 0 Syy
  have hinv₀ : S₀⁻¹ = Matrix.fromBlocks Sxx⁻¹ 0 0 Syy⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hx : Sxx * Sxx⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Sxx ((Matrix.isUnit_iff_isUnit_det Sxx).mp hxx.isUnit)
    have hy : Syy * Syy⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Syy ((Matrix.isUnit_iff_isUnit_det Syy).mp hyy.isUnit)
    simp [S₀, Matrix.fromBlocks_multiply, hx, hy, Matrix.fromBlocks_one]
  have htrace : (S₀⁻¹ * S).trace = (Fintype.card (ι ⊕ κ) : ℝ) := by
    have hx : Sxx⁻¹ * Sxx = 1 :=
      Matrix.nonsing_inv_mul Sxx ((Matrix.isUnit_iff_isUnit_det Sxx).mp hxx.isUnit)
    have hy : Syy⁻¹ * Syy = 1 :=
      Matrix.nonsing_inv_mul Syy ((Matrix.isUnit_iff_isUnit_det Syy).mp hyy.isUnit)
    have hmul : S₀⁻¹ * S = Matrix.fromBlocks 1 (Sxx⁻¹ * Sxy) (Syy⁻¹ * Sxyᵀ) 1 := by
      simp [S, hinv₀, Matrix.fromBlocks_multiply, hx, hy]
    simp [hmul, Matrix.trace, Fintype.sum_sum_type, Fintype.card_sum]
  rw [klDiv_jointGaussian_eq_klDiv_indep m hS,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m hS hS₀,
    hdet₀, htrace, gaussianMutualInfo_eq_half_log hxx hyy hS]
  ring

/-- Measure-theoretic identification (`ℝ≥0∞`-valued): the `InformationTheory.mutualInfo` of a joint
nondegenerate Gaussian measure equals `ENNReal.ofReal (gaussianMutualInfo Sxx Syy S)`
(`\label{MI_1_1}`). -/
theorem mutualInfo_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    InformationTheory.mutualInfo
      ((ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)).map
        EuclideanSpace.sumEquivProd) =
      ENNReal.ofReal (gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  have hS₀ : (Matrix.fromBlocks Sxx 0 0 Syy).PosDef := posDef_fromBlocks_diag hxx hyy
  have hfin : InformationTheory.mutualInfo
      ((ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)).map
        EuclideanSpace.sumEquivProd) ≠ ∞ := by
    rw [klDiv_jointGaussian_eq_klDiv_indep m hS]
    exact InformationTheory.klDiv_multivariateGaussian_ne_top hS hS₀
  rw [← ENNReal.ofReal_toReal hfin, toReal_mutualInfo_multivariateGaussian m hS]

/-- Random-variable mutual information `InformationTheory.mutualInfoRV X Y Prob` for jointly
Gaussian random vectors `(X, Y)` equals `ENNReal.ofReal (gaussianMutualInfo Sxx Syy S)`
(`\label{MI_1_1}`). -/
theorem mutualInfoRV_eq_gaussianMutualInfo {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (m : EuclideanSpace ℝ (ι ⊕ κ))
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef)
    (hXY : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω))
      (ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)) Prob) :
    InformationTheory.mutualInfoRV X Y Prob =
      ENNReal.ofReal (gaussianMutualInfo Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)) := by
  have hpair : Prob.map (fun ω ↦ (X ω, Y ω)) =
      (ProbabilityTheory.multivariateGaussian m (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy)).map
        EuclideanSpace.sumEquivProd := by
    rw [← hXY.map_eq]
    change Prob.map (⇑EuclideanSpace.sumEquivProd ∘
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω)) = _
    rw [AEMeasurable.map_map_of_aemeasurable
      EuclideanSpace.sumEquivProd.continuous.measurable.aemeasurable hXY.aemeasurable]
  rw [InformationTheory.mutualInfoRV_def, hpair, mutualInfo_multivariateGaussian m hS]

end JointGaussianMutualInfoMeasure

section KalmanMutualInformation

/-- Gain-parameterized mutual information `I(X_{k|k-1}, Z_k) = (1 / 2) * log (det P / det Σ_k(K))`
between the predicted state and the measurement (`\label{MI_KF}`). -/
noncomputable def kalmanMutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (P.det / (josephCov P H R K).det)

lemma kalmanMutualInfo_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) :
    kalmanMutualInfo P H R K = (1 / 2 : ℝ) * Real.log (P.det / (josephCov P H R K).det) := by
  unfold kalmanMutualInfo; rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Differential-entropy difference representation (`\label{MI_KF}`):
`kalmanMutualInfo P H R K = gaussianEntropy P - gaussianEntropy (josephCov P H R K)`. -/
theorem kalmanMutualInfo_eq_entropy_sub {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanMutualInfo P H R K = gaussianEntropy P - gaussianEntropy (josephCov P H R K) := by
  have hK : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  rw [kalmanMutualInfo_def, gaussianEntropy_eq_add_log_det hP,
    gaussianEntropy_eq_add_log_det hK, Real.log_div hP.det_pos.ne' hK.det_pos.ne']
  ring

/-- Uncertainty-reduction identity (`\label{MI_KF}`): for the discrete-time state-space model
`X_k ~ 𝒩(x_pred, P)` and `Z_k = H X_k + V_k`, `kalmanMutualInfo P H R K` equals the reduction in
Lebesgue differential entropy from the prior state `X_k` to the a posteriori state estimation error
`X_k - \hat{X}_k(K)`. -/
theorem coe_kalmanMutualInfo_eq_multivariateDiffEntropy_sub {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    (kalmanMutualInfo P H R K : EReal) =
      InformationTheory.multivariateDiffEntropy (Prob.map X) -
        InformationTheory.multivariateDiffEntropy
          (Prob.map (stateEstimationError H K x_pred X V)) := by
  have hK : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  have herr := hasLaw_stateEstimationError H K hP.posSemidef hR.posSemidef hX hV hXV
  rw [kalmanMutualInfo_eq_entropy_sub hP hR K, EReal.coe_sub,
    coe_gaussianEntropy_eq_multivariateDiffEntropy x_pred hP,
    coe_gaussianEntropy_eq_multivariateDiffEntropy 0 hK,
    hX.map_eq, herr.map_eq]

/-- At the optimal Kalman gain `kalmanGain P H R`, `kalmanMutualInfo` coincides with the
Shannon mutual information of the joint state-measurement Gaussian (`\label{MI_KF}`). -/
theorem jointStateMeasurementMutualInfo_eq_kalman {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    gaussianMutualInfo P (innovationCov P H R) (jointStateMeasurementCov P H R) =
      kalmanMutualInfo P H R (kalmanGain P H R) := by
  have hjoint := jointStateMeasurementCov_posDef (H := H) hP hR
  rw [jointStateMeasurementCov_def] at hjoint ⊢
  rw [gaussianMutualInfo_eq_schur₂₂ hjoint,
    ← josephCov_at_kalmanGain_eq_schur hP hR,
    kalmanMutualInfo_def]

/-- Exact random-variable mutual information between the predicted state `X_k` and measurement
`Z_k = H X_k + V_k` (`\label{MI_KF}`):
`InformationTheory.mutualInfoRV X (measurementVec H X V) Prob` equals
`ENNReal.ofReal (kalmanMutualInfo P H R (kalmanGain P H R))`. -/
theorem mutualInfoRV_state_measurement_eq_kalman {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    InformationTheory.mutualInfoRV X (measurementVec H X V) Prob =
      ENNReal.ofReal (kalmanMutualInfo P H R (kalmanGain P H R)) := by
  have hlaw := hasLaw_jointStateMeasurement H hP.posSemidef hR.posSemidef hX hV hXV
  rw [jointStateMeasurementGaussian_def, jointStateMeasurementCov_def] at hlaw
  have hsymm : (P * Hᵀ)ᵀ = H * P := by
    have hP_symm : Pᵀ = P := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    simp [Matrix.transpose_mul, hP_symm]
  rw [← hsymm] at hlaw
  have hjoint : (Matrix.fromBlocks P (P * Hᵀ) (P * Hᵀ)ᵀ (innovationCov P H R)).PosDef := by
    rw [hsymm, ← jointStateMeasurementCov_def]
    exact jointStateMeasurementCov_posDef (H := H) hP hR
  rw [mutualInfoRV_eq_gaussianMutualInfo (jointStateMeasurementMean x_pred H) hjoint hlaw,
    hsymm, ← jointStateMeasurementCov_def, jointStateMeasurementMutualInfo_eq_kalman hP hR]

/-- Global maximization of Shannon mutual information: for every gain matrix `K`,
`kalmanMutualInfo P H R K ≤ kalmanMutualInfo P H R (kalmanGain P H R)`
(`\label{Kalman_filter_gain}`). -/
theorem kalmanMutualInfo_le_kalmanGain {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanMutualInfo P H R K ≤ kalmanMutualInfo P H R (kalmanGain P H R) := by
  rw [kalmanMutualInfo_def, kalmanMutualInfo_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hK : 0 < (josephCov P H R K).det := (josephCov_posDef hP hR K).det_pos
  have hK0 : 0 < (josephCov P H R (kalmanGain P H R)).det :=
    (josephCov_posDef hP hR (kalmanGain P H R)).det_pos
  refine Real.log_le_log (div_pos hP.det_pos hK) ?_
  exact div_le_div_of_nonneg_left hP.det_pos.le hK0 (det_josephCov_ge hP hR K)

/-- Uniqueness of the mutual-information-maximizing gain:
`kalmanMutualInfo P H R K = kalmanMutualInfo P H R (kalmanGain P H R)` holds if and only if
`K = kalmanGain P H R` (`\label{Kalman_filter_gain}`). -/
theorem kalmanMutualInfo_eq_iff {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanMutualInfo P H R K = kalmanMutualInfo P H R (kalmanGain P H R) ↔
      K = kalmanGain P H R := by
  have hK : 0 < (josephCov P H R K).det := (josephCov_posDef hP hR K).det_pos
  have hK0 : 0 < (josephCov P H R (kalmanGain P H R)).det :=
    (josephCov_posDef hP hR (kalmanGain P H R)).det_pos
  rw [kalmanMutualInfo_def, kalmanMutualInfo_def, mul_right_inj' (by norm_num),
    Real.log_injOn_pos.eq_iff (div_pos hP.det_pos hK) (div_pos hP.det_pos hK0),
    div_eq_div_iff hK.ne' hK0.ne', mul_right_inj' hP.det_pos.ne', eq_comm]
  exact det_josephCov_eq_iff hP hR K

end KalmanMutualInformation

end Papers.arxiv_2101_00757

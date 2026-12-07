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

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2404_15359.LossEquivalence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gauss–Newton Equivalence, Strict Descent, and Line Search

Formalization of Section IV-B (, `damped.tex` lines 52–101) of Kullberg,
Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters: A unified framework for improved
iterated filtering via smoothing* (`arXiv:2404.15359`):

1. **Whitened residual Jacobian and normal matrix (`damped.tex` lines 64–78)**:
   block Jacobian `whitenedResidualJacobian`, exact Fréchet derivative
   `hasFDerivAt_whitenedResidual`, normal-matrix identity `whitenedResidualJacobian_transpose_mul`,
   and Riesz gradient `hasFDerivAt_twoStepJointLoss`.
2. **Gauss–Newton equivalence**:
   `add_gnStep_eq_difSingleStep_of_eval` and `analytical_add_gnStep_eq_difSingleStep` proving
   that one DIF smoothing step equals one Gauss–Newton step `s + gnStep` on the whitened
   least-squares objective.
3. **Descent and Armijo / strong Wolfe line search (`damped.tex` lines 92–101)**:
   directional derivative `twoStepLoss_fderiv_gnStep_eq_neg`, strict descent
   `twoStepLoss_strict_descent`, global strong Wolfe existence `exists_armijo_twoStepLoss`, and
   finite-step geometric Armijo backtracking termination `exists_backtrack_pow_armijo_twoStepLoss`.

## Main declarations

* `Papers.arxiv_2404_15359.whitenedResidualJacobian`,
  `Papers.arxiv_2404_15359.whitenedResidualJacobian_def`,
  `Papers.arxiv_2404_15359.hasFDerivAt_whitenedResidual`,
  `Papers.arxiv_2404_15359.whitenedResidualJacobian_transpose_mul`,
  `Papers.arxiv_2404_15359.twoStepLossGradVec`,
  `Papers.arxiv_2404_15359.hasFDerivAt_twoStepJointLoss`.
* `Papers.arxiv_2404_15359.gnStep`,
  `Papers.arxiv_2404_15359.add_gnStep_eq_difSingleStep_of_eval`,
  `Papers.arxiv_2404_15359.analytical_add_gnStep_eq_difSingleStep`.
* `Papers.arxiv_2404_15359.twoStepLoss_fderiv_gnStep_eq_neg`,
  `Papers.arxiv_2404_15359.twoStepLoss_strict_descent`,
  `Papers.arxiv_2404_15359.exists_armijo_twoStepLoss`,
  `Papers.arxiv_2404_15359.exists_backtrack_pow_armijo_twoStepLoss`.

## Source correspondence

* `sections/damped.tex`: , lines 52–101.

## Formalization Notes

None (see `LossEquivalence.lean` and `DampedDIF.lean` for Appendix B and Algorithm 2 errata).
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open Filter MeasureTheory Matrix Optimization ProbabilityTheory Real
open scoped MatrixOrder RealInnerProductSpace Topology

section GaussNewtonAndArmijo

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Whitened residual Jacobian matrix `J` (`damped.tex`, lines 68–76):
`[[P₀⁻¹/², 0], [0, -Rtilde⁻¹/² * A_h], [-Qtilde⁻¹/² * A_f, Qtilde⁻¹/²]]`. -/
noncomputable def whitenedResidualJacobian
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    Matrix (nx ⊕ (ny ⊕ nx)) (nx ⊕ nx) ℝ :=
  Matrix.fromRows
    (Matrix.fromCols (CFC.sqrt P₀⁻¹) 0)
    (Matrix.fromRows
      (Matrix.fromCols 0 (-(CFC.sqrt Rtilde⁻¹ * A_h)))
      (Matrix.fromCols (-(CFC.sqrt Qtilde⁻¹ * A_f)) (CFC.sqrt Qtilde⁻¹)))

/-- Definitional unfolding of `whitenedResidualJacobian`. -/
lemma whitenedResidualJacobian_def
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h =
      Matrix.fromRows
        (Matrix.fromCols (CFC.sqrt P₀⁻¹) 0)
        (Matrix.fromRows
          (Matrix.fromCols 0 (-(CFC.sqrt Rtilde⁻¹ * A_h)))
          (Matrix.fromCols (-(CFC.sqrt Qtilde⁻¹ * A_f)) (CFC.sqrt Qtilde⁻¹))) := rfl

/-- Exact Fréchet derivative of `whitenedResidual` (`damped.tex`, line 68). -/
theorem hasFDerivAt_whitenedResidual
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny}
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    {A_f : Matrix nx nx ℝ} {A_h : Matrix ny nx ℝ}
    {s : EuclideanSpace ℝ (nx ⊕ nx)}
    (hf : HasFDerivAt f ⟨A_f.toEuclideanLin, continuous_toEuclideanLin A_f⟩
      (EuclideanSpace.sumEquivProd s).1)
    (hh : HasFDerivAt h ⟨A_h.toEuclideanLin, continuous_toEuclideanLin A_h⟩
      (EuclideanSpace.sumEquivProd s).2) :
    HasFDerivAt (whitenedResidual f h P₀ Qtilde Rtilde x₀ y)
      ⟨(whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h).toEuclideanLin,
        continuous_toEuclideanLin _⟩ s := by
  let e := (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (nx ⊕ nx) ≃L[ℝ]
    EuclideanSpace ℝ nx × EuclideanSpace ℝ nx)
  let π₁ : EuclideanSpace ℝ (nx ⊕ nx) →L[ℝ] EuclideanSpace ℝ nx :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ nx) (EuclideanSpace ℝ nx)).comp
      e.toContinuousLinearMap
  let π₂ : EuclideanSpace ℝ (nx ⊕ nx) →L[ℝ] EuclideanSpace ℝ nx :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ nx) (EuclideanSpace ℝ nx)).comp
      e.toContinuousLinearMap
  let AfL : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ nx :=
    ⟨A_f.toEuclideanLin, continuous_toEuclideanLin A_f⟩
  let AhL : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ ny :=
    ⟨A_h.toEuclideanLin, continuous_toEuclideanLin A_h⟩
  let WP : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ nx :=
    ⟨(CFC.sqrt P₀⁻¹).toEuclideanLin, continuous_toEuclideanLin _⟩
  let WR : EuclideanSpace ℝ ny →L[ℝ] EuclideanSpace ℝ ny :=
    ⟨(CFC.sqrt Rtilde⁻¹).toEuclideanLin, continuous_toEuclideanLin _⟩
  let WQ : EuclideanSpace ℝ nx →L[ℝ] EuclideanSpace ℝ nx :=
    ⟨(CFC.sqrt Qtilde⁻¹).toEuclideanLin, continuous_toEuclideanLin _⟩
  let eMid := (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (ny ⊕ nx) ≃L[ℝ]
    EuclideanSpace ℝ ny × EuclideanSpace ℝ nx).symm.toContinuousLinearMap
  let eOut := (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (nx ⊕ (ny ⊕ nx)) ≃L[ℝ]
    EuclideanSpace ℝ nx × EuclideanSpace ℝ (ny ⊕ nx)).symm.toContinuousLinearMap
  have h₁ : HasFDerivAt (fun z ↦ WP (π₁ z - x₀)) (WP.comp π₁) s :=
    WP.hasFDerivAt.comp s (π₁.hasFDerivAt.sub_const x₀)
  have h₂ : HasFDerivAt (fun z ↦ WR (y - h (π₂ z))) (WR.comp (-(AhL.comp π₂))) s :=
    (WR.hasFDerivAt.comp s ((hasFDerivAt_const y s).sub (hh.comp s π₂.hasFDerivAt))).congr_fderiv
      (by ext v; simp [AhL])
  have h₃ : HasFDerivAt (fun z ↦ WQ (π₂ z - f (π₁ z))) (WQ.comp (π₂ - AfL.comp π₁)) s :=
    WQ.hasFDerivAt.comp s (π₂.hasFDerivAt.sub (hf.comp s π₁.hasFDerivAt))
  have hall : HasFDerivAt (whitenedResidual f h P₀ Qtilde Rtilde x₀ y)
      (eOut.comp ((WP.comp π₁).prod (eMid.comp ((WR.comp (-(AhL.comp π₂))).prod
        (WQ.comp (π₂ - AfL.comp π₁)))))) s :=
    eOut.hasFDerivAt.comp s (h₁.prodMk (eMid.hasFDerivAt.comp s (h₂.prodMk h₃)))
  refine hall.congr_fderiv ?_
  ext v (i | j | i)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_mk', Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    change (WP (π₁ v)) i =
      (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h *ᵥ v.ofLp) (Sum.inl i)
    rw [whitenedResidualJacobian_def, Matrix.fromRows_mulVec]
    simp only [Sum.elim_inl, Matrix.fromCols_mulVec, Matrix.zero_mulVec, add_zero]
    rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      neg_apply, ContinuousLinearMap.coe_mk', Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    change (WR (-(AhL (π₂ v)))) j =
      (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h *ᵥ v.ofLp) (Sum.inr (Sum.inl j))
    rw [whitenedResidualJacobian_def, Matrix.fromRows_mulVec]
    simp only [Sum.elim_inr, Matrix.fromRows_mulVec, Sum.elim_inl, Matrix.fromCols_mulVec,
      Matrix.zero_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply, zero_add]
    rw [map_neg, WithLp.ofLp_neg, Pi.neg_apply]
    rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.coe_mk', Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    change (WQ (π₂ v - AfL (π₁ v))) i =
      (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h *ᵥ v.ofLp) (Sum.inr (Sum.inr i))
    rw [whitenedResidualJacobian_def, Matrix.fromRows_mulVec]
    simp only [Sum.elim_inr, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.neg_apply]
    change (WQ (π₂ v - AfL (π₁ v))) i =
      -((CFC.sqrt Qtilde⁻¹) *ᵥ (A_f *ᵥ (v.ofLp ∘ Sum.inl))) i +
        ((CFC.sqrt Qtilde⁻¹) *ᵥ (v.ofLp ∘ Sum.inr)) i
    rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, sub_eq_neg_add]
    rfl

/-- Normal-matrix identity: for positive semidefinite `P₀`, `Qtilde`, `Rtilde`,
`Jᵀ * J = jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h`. -/
theorem whitenedResidualJacobian_transpose_mul
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h)ᵀ *
        whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h =
      jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h := by
  have hWP : (CFC.sqrt P₀⁻¹)ᵀ * CFC.sqrt P₀⁻¹ = P₀⁻¹ := cfc_sqrt_inv_sq_eq hP₀
  have hWR : (CFC.sqrt Rtilde⁻¹)ᵀ * CFC.sqrt Rtilde⁻¹ = Rtilde⁻¹ := cfc_sqrt_inv_sq_eq hR
  have hWQ : (CFC.sqrt Qtilde⁻¹)ᵀ * CFC.sqrt Qtilde⁻¹ = Qtilde⁻¹ := cfc_sqrt_inv_sq_eq hQ
  rw [whitenedResidualJacobian_def, jointTwoStepPrecision_def]
  ext (i | i) (j | j)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply]
    have h1 : (∑ k : nx, (CFC.sqrt P₀⁻¹) k i * (CFC.sqrt P₀⁻¹) k j) = P₀⁻¹ i j := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hWP i) j
    have h2 : (∑ k : nx, (-(CFC.sqrt Qtilde⁻¹ * A_f)) k i *
          (-(CFC.sqrt Qtilde⁻¹ * A_f)) k j) =
        (A_fᵀ * Qtilde⁻¹ * A_f) i j := by
      have hsq : (-(CFC.sqrt Qtilde⁻¹ * A_f))ᵀ * (-(CFC.sqrt Qtilde⁻¹ * A_f)) =
          A_fᵀ * Qtilde⁻¹ * A_f := by
        rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul,
          Matrix.mul_assoc A_fᵀ, ← Matrix.mul_assoc (CFC.sqrt Qtilde⁻¹)ᵀ, hWQ, ← Matrix.mul_assoc]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hsq i) j
    rw [h1, h2, zero_add]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.fromBlocks_apply₁₂]
    have h12 : -(A_fᵀ * Qtilde⁻¹) = (-(CFC.sqrt Qtilde⁻¹ * A_f))ᵀ * CFC.sqrt Qtilde⁻¹ := by
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.transpose_mul, Matrix.mul_assoc, hWQ]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun h12.symm i) j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.fromBlocks_apply₂₁]
    have h21 : -(Qtilde⁻¹ * A_f) = (CFC.sqrt Qtilde⁻¹)ᵀ * (-(CFC.sqrt Qtilde⁻¹ * A_f)) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc (CFC.sqrt Qtilde⁻¹)ᵀ, hWQ]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun h21.symm i) j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply]
    have h1 : (∑ k : ny, (-(CFC.sqrt Rtilde⁻¹ * A_h)) k i *
          (-(CFC.sqrt Rtilde⁻¹ * A_h)) k j) =
        (A_hᵀ * Rtilde⁻¹ * A_h) i j := by
      have hsq : (-(CFC.sqrt Rtilde⁻¹ * A_h))ᵀ * (-(CFC.sqrt Rtilde⁻¹ * A_h)) =
          A_hᵀ * Rtilde⁻¹ * A_h := by
        rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul,
          Matrix.mul_assoc A_hᵀ, ← Matrix.mul_assoc (CFC.sqrt Rtilde⁻¹)ᵀ, hWR, ← Matrix.mul_assoc]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hsq i) j
    have h2 : (∑ k : nx, (CFC.sqrt Qtilde⁻¹) k i * (CFC.sqrt Qtilde⁻¹) k j) = Qtilde⁻¹ i j := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hWQ i) j
    rw [h1, h2, add_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Gradient vector `Jᵀ r(s)` of `twoStepJointLoss`. -/
noncomputable def twoStepLossGradVec
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) : EuclideanSpace ℝ (nx ⊕ nx) :=
  (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h)ᵀ.toEuclideanLin
    (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)

/-- Exact Fréchet derivative of `twoStepJointLoss` at `s`, showing its Riesz gradient equals
`Jᵀ r(s) = twoStepLossGradVec`. -/
theorem hasFDerivAt_twoStepJointLoss
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny}
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    {A_f : Matrix nx nx ℝ} {A_h : Matrix ny nx ℝ}
    {s : EuclideanSpace ℝ (nx ⊕ nx)}
    (hf : HasFDerivAt f ⟨A_f.toEuclideanLin, continuous_toEuclideanLin A_f⟩
      (EuclideanSpace.sumEquivProd s).1)
    (hh : HasFDerivAt h ⟨A_h.toEuclideanLin, continuous_toEuclideanLin A_h⟩
      (EuclideanSpace.sumEquivProd s).2) :
    HasFDerivAt (twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y)
      (innerSL ℝ (twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s)) s := by
  have hr : HasFDerivAt (whitenedResidual f h P₀ Qtilde Rtilde x₀ y)
      ⟨(whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h).toEuclideanLin,
        continuous_toEuclideanLin _⟩ s :=
    hasFDerivAt_whitenedResidual P₀ Qtilde Rtilde x₀ y hf hh
  have hnorm := (hr.norm_sq).const_mul (2⁻¹ : ℝ)
  have hfun : twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y =
      fun z ↦ 2⁻¹ * ‖whitenedResidual f h P₀ Qtilde Rtilde x₀ y z‖ ^ 2 := by
    ext z
    rw [norm_sq_whitenedResidual_eq_two_mul_twoStepLoss f h hP₀ hQ hR x₀ y z]
    ring
  rw [hfun]
  refine hnorm.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_mk', nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  set r := whitenedResidual f h P₀ Qtilde Rtilde x₀ y s
  set J := whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h
  have hinner : ⟪r, J.toEuclideanLin v⟫ =
      ⟪twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s, v⟫ := by
    calc
      ⟪r, J.toEuclideanLin v⟫
          = r.ofLp ⬝ᵥ (J *ᵥ v.ofLp) := by
            rw [PiLp.inner_apply]
            simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = (r.ofLp ᵥ* J) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (Jᵀ *ᵥ r.ofLp) ⬝ᵥ v.ofLp := by rw [← Matrix.mulVec_transpose]
      _ = ⟪twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s, v⟫ := by
            rw [PiLp.inner_apply]
            simp only [twoStepLossGradVec, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]
  ring

/-- Gauss–Newton search direction `p = -(Jᵀ J)⁻¹ Jᵀ r` (,
`damped.tex` line 64). -/
noncomputable def gnStep
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (r : EuclideanSpace ℝ (nx ⊕ (ny ⊕ nx))) : EuclideanSpace ℝ (nx ⊕ nx) :=
  let J := whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h;
  -((Jᵀ * J)⁻¹).toEuclideanLin (Jᵀ.toEuclideanLin r)

/-- Exact equivalence between one Gauss–Newton step `s + gnStep` and `difSingleStep`
for any linearization `(A_f, b_f, Ω_f)` and `(A_h, b_h, Ω_h)` satisfying pointwise evaluation
`A_f xPrev + b_f = f xPrev` and `A_h xCurr + b_h = h xCurr` (`damped.tex`, lines 64–90). -/
theorem add_gnStep_eq_difSingleStep_of_eval
    (linF : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix nx nx ℝ × EuclideanSpace ℝ nx × Matrix nx nx ℝ)
    (linH : EuclideanSpace ℝ nx → Matrix nx nx ℝ →
      Matrix ny nx ℝ × EuclideanSpace ℝ ny × Matrix ny ny ℝ)
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) {P₀ : Matrix nx nx ℝ} (y : EuclideanSpace ℝ ny)
    (PbarPrev PbarCurr : Matrix nx nx ℝ) (s : EuclideanSpace ℝ (nx ⊕ nx))
    (hP₀ : P₀.PosDef)
    (hQ : (Q + (linF (EuclideanSpace.sumEquivProd s).1 PbarPrev).2.2).PosDef)
    (hR : (R + (linH (EuclideanSpace.sumEquivProd s).2 PbarCurr).2.2).PosDef)
    (hevalF : (linF (EuclideanSpace.sumEquivProd s).1 PbarPrev).1.toEuclideanLin
        (EuclideanSpace.sumEquivProd s).1 +
        (linF (EuclideanSpace.sumEquivProd s).1 PbarPrev).2.1 =
      f (EuclideanSpace.sumEquivProd s).1)
    (hevalH : (linH (EuclideanSpace.sumEquivProd s).2 PbarCurr).1.toEuclideanLin
        (EuclideanSpace.sumEquivProd s).2 +
        (linH (EuclideanSpace.sumEquivProd s).2 PbarCurr).2.1 =
      h (EuclideanSpace.sumEquivProd s).2) :
    let xPrev := (EuclideanSpace.sumEquivProd s).1
    let xCurr := (EuclideanSpace.sumEquivProd s).2
    let A_f := (linF xPrev PbarPrev).1
    let Ω_f := (linF xPrev PbarPrev).2.2
    let A_h := (linH xCurr PbarCurr).1
    let Ω_h := (linH xCurr PbarCurr).2.2
    let r := whitenedResidual f h P₀ (Q + Ω_f) (R + Ω_h) x₀ y s
    let out := difSingleStep linF linH Q R x₀ P₀ y xPrev PbarPrev xCurr PbarCurr
    s + gnStep P₀ (Q + Ω_f) (R + Ω_h) A_f A_h r =
      EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1) := by
  dsimp only
  set xPrev := (EuclideanSpace.sumEquivProd s).1
  set xCurr := (EuclideanSpace.sumEquivProd s).2
  set A_f := (linF xPrev PbarPrev).1
  set b_f := (linF xPrev PbarPrev).2.1
  set Ω_f := (linF xPrev PbarPrev).2.2
  set A_h := (linH xCurr PbarCurr).1
  set b_h := (linH xCurr PbarCurr).2.1
  set Ω_h := (linH xCurr PbarCurr).2.2
  set Qtilde := Q + Ω_f
  set Rtilde := R + Ω_h
  set J := whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h
  set H := jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h
  have hJTJ : Jᵀ * J = H :=
    whitenedResidualJacobian_transpose_mul hP₀.posSemidef hQ.posSemidef hR.posSemidef A_f A_h
  have hHpos : H.PosDef := posDef_jointTwoStepPrecision A_f A_h hP₀ hQ hR
  have hHinv_mul : H⁻¹ * H = 1 :=
    Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hHpos.isUnit)
  have hWP : (CFC.sqrt P₀⁻¹)ᵀ * CFC.sqrt P₀⁻¹ = P₀⁻¹ := cfc_sqrt_inv_sq_eq hP₀.posSemidef
  have hWR : (CFC.sqrt Rtilde⁻¹)ᵀ * CFC.sqrt Rtilde⁻¹ = Rtilde⁻¹ :=
    cfc_sqrt_inv_sq_eq hR.posSemidef
  have hWQ : (CFC.sqrt Qtilde⁻¹)ᵀ * CFC.sqrt Qtilde⁻¹ = Qtilde⁻¹ :=
    cfc_sqrt_inv_sq_eq hQ.posSemidef
  have hgrad : (Jᵀ *ᵥ (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s).ofLp) =
      Sum.elim
        (P₀⁻¹ *ᵥ (xPrev.ofLp - x₀.ofLp) - A_fᵀ *ᵥ (Qtilde⁻¹ *ᵥ (xCurr.ofLp - (f xPrev).ofLp)))
        (-(A_hᵀ *ᵥ (Rtilde⁻¹ *ᵥ (y.ofLp - (h xCurr).ofLp))) +
          Qtilde⁻¹ *ᵥ (xCurr.ofLp - (f xPrev).ofLp)) := by
    change (whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h)ᵀ *ᵥ
        (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s).ofLp = _
    rw [whitenedResidualJacobian_def, Matrix.transpose_fromRows, Matrix.transpose_fromRows,
      Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.transpose_fromCols,
      Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec,
      Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
    have h1 : (CFC.sqrt P₀⁻¹)ᵀ *ᵥ ((CFC.sqrt P₀⁻¹).toEuclideanLin (xPrev - x₀)).ofLp =
        P₀⁻¹ *ᵥ (xPrev.ofLp - x₀.ofLp) := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hWP]; rfl
    have h2 : (-(CFC.sqrt Rtilde⁻¹ * A_h))ᵀ *ᵥ
          ((CFC.sqrt Rtilde⁻¹).toEuclideanLin (y - h xCurr)).ofLp =
        -(A_hᵀ *ᵥ (Rtilde⁻¹ *ᵥ (y.ofLp - (h xCurr).ofLp))) := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mulVec, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc A_hᵀ, hWR,
        ← Matrix.mulVec_mulVec]; rfl
    have h3 : (-(CFC.sqrt Qtilde⁻¹ * A_f))ᵀ *ᵥ
          ((CFC.sqrt Qtilde⁻¹).toEuclideanLin (xCurr - f xPrev)).ofLp =
        -(A_fᵀ *ᵥ (Qtilde⁻¹ *ᵥ (xCurr.ofLp - (f xPrev).ofLp))) := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mulVec, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc A_fᵀ, hWQ,
        ← Matrix.mulVec_mulVec]; rfl
    have h4 : (CFC.sqrt Qtilde⁻¹)ᵀ *ᵥ
          ((CFC.sqrt Qtilde⁻¹).toEuclideanLin (xCurr - f xPrev)).ofLp =
        Qtilde⁻¹ *ᵥ (xCurr.ofLp - (f xPrev).ofLp) := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hWQ]; rfl
    have hzero₁ : (0 : Matrix nx nx ℝ)ᵀ *ᵥ
        ((CFC.sqrt P₀⁻¹).toEuclideanLin (xPrev - x₀)).ofLp = 0 := by
      rw [Matrix.transpose_zero, Matrix.zero_mulVec]
    have hzero₃ : (0 : Matrix nx ny ℝ) *ᵥ
        ((CFC.sqrt Rtilde⁻¹).toEuclideanLin (y - h xCurr)).ofLp = 0 := Matrix.zero_mulVec _
    ext (i | i)
    · simp only [Pi.add_apply, Sum.elim_inl]
      change ((CFC.sqrt P₀⁻¹)ᵀ *ᵥ ((CFC.sqrt P₀⁻¹).toEuclideanLin (xPrev - x₀)).ofLp) i +
          (((0 : Matrix nx ny ℝ) *ᵥ ((CFC.sqrt Rtilde⁻¹).toEuclideanLin (y - h xCurr)).ofLp) i +
          ((-(CFC.sqrt Qtilde⁻¹ * A_f))ᵀ *ᵥ
            ((CFC.sqrt Qtilde⁻¹).toEuclideanLin (xCurr - f xPrev)).ofLp) i) = _
      rw [h1, hzero₃, h3]
      simp [sub_eq_add_neg]
    · simp only [Pi.add_apply, Sum.elim_inr]
      change ((0 : Matrix nx nx ℝ)ᵀ *ᵥ ((CFC.sqrt P₀⁻¹).toEuclideanLin (xPrev - x₀)).ofLp) i +
          (((-(CFC.sqrt Rtilde⁻¹ * A_h))ᵀ *ᵥ
            ((CFC.sqrt Rtilde⁻¹).toEuclideanLin (y - h xCurr)).ofLp) i +
          ((CFC.sqrt Qtilde⁻¹)ᵀ *ᵥ
            ((CFC.sqrt Qtilde⁻¹).toEuclideanLin (xCurr - f xPrev)).ofLp) i) = _
      rw [hzero₁, h2, h4]
      simp
  have hrhs : H *ᵥ s.ofLp - Jᵀ *ᵥ (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s).ofLp =
      Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - A_fᵀ *ᵥ (Qtilde⁻¹ *ᵥ b_f.ofLp))
        (Qtilde⁻¹ *ᵥ b_f.ofLp + A_hᵀ *ᵥ (Rtilde⁻¹ *ᵥ (y.ofLp - b_h.ofLp))) := by
    have hf_eq : (f xPrev).ofLp = A_f *ᵥ xPrev.ofLp + b_f.ofLp := by
      rw [← hevalF]; simp [Matrix.toLpLin_apply]
    have hh_eq : (h xCurr).ofLp = A_h *ᵥ xCurr.ofLp + b_h.ofLp := by
      rw [← hevalH]; simp [Matrix.toLpLin_apply]
    have hs_elim : s.ofLp = Sum.elim xPrev.ofLp xCurr.ofLp := by
      ext (i | i) <;> rfl
    rw [hs_elim, hgrad]
    dsimp only [H]
    rw [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i)
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Sum.elim_inl, Matrix.add_mulVec,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, hf_eq]
      ring
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Sum.elim_inr, Matrix.add_mulVec,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
        hf_eq, hh_eq]
      ring
  have hnormal := inv_jointTwoStepPrecision_mulVec_eq A_f A_h x₀ b_f y b_h hP₀ hQ hR
  dsimp only at hnormal
  have hstep_vec : (s + gnStep P₀ Qtilde Rtilde A_f A_h
        (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)).ofLp =
      H⁻¹ *ᵥ (H *ᵥ s.ofLp - Jᵀ *ᵥ (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s).ofLp) := by
    rw [gnStep, hJTJ]
    simp only [WithLp.ofLp_add, WithLp.ofLp_neg, Matrix.toLpLin_apply]
    have hHs : H⁻¹ *ᵥ (H *ᵥ s.ofLp) = s.ofLp := by
      rw [Matrix.mulVec_mulVec, hHinv_mul, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, hHs]
    dsimp only [J]
    abel
  set out := difSingleStep linF linH Q R x₀ P₀ y xPrev PbarPrev xCurr PbarCurr
  have hout1 : out.1 = rtsSmoothMean x₀ (A_f.toEuclideanLin x₀ + b_f)
      ((A_f.toEuclideanLin x₀ + b_f) +
        (kalmanFilterGain A_h Rtilde (kalmanTimeUpdateCov A_f 1 Qtilde P₀)).toEuclideanLin
          (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h))
      (rtsSmoothingGain A_f Qtilde P₀) := by
    dsimp only [out]
    rw [difSingleStep_def]
    dsimp only
    rw [kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov, kfMeasUpdateMean_def]
  have hout2 : out.2.2.1 = (A_f.toEuclideanLin x₀ + b_f) +
      (kalmanFilterGain A_h Rtilde (kalmanTimeUpdateCov A_f 1 Qtilde P₀)).toEuclideanLin
        (y - A_h.toEuclideanLin (A_f.toEuclideanLin x₀ + b_f) - b_h) := by
    dsimp only [out]
    rw [difSingleStep_def]
    dsimp only
    rw [kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov, kfMeasUpdateMean_def]
  have hsol : (s + gnStep P₀ Qtilde Rtilde A_f A_h
        (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)).ofLp =
      Sum.elim out.1.ofLp out.2.2.1.ofLp := by
    rw [hstep_vec, hrhs, hout1, hout2]
    exact hnormal
  ext (i | i)
  · exact congr_fun hsol (Sum.inl i)
  · exact congr_fun hsol (Sum.inr i)

/-- Exact Gauss–Newton equivalence for `analyticalAffine`: one step of `difSingleStep`
with analytical linearization coincides with `s + gnStep` (`damped.tex`, lines 64–90). -/
theorem analytical_add_gnStep_eq_difSingleStep
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {Q P₀ : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (PbarPrev PbarCurr : Matrix nx nx ℝ) (s : EuclideanSpace ℝ (nx ⊕ nx))
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let xPrev := (EuclideanSpace.sumEquivProd s).1
    let xCurr := (EuclideanSpace.sumEquivProd s).2
    let A_f := analyticalLinearizationMatrix f xPrev
    let A_h := analyticalLinearizationMatrix h xCurr
    let r := whitenedResidual f h P₀ Q R x₀ y s
    let out := difSingleStep (analyticalAffine f) (analyticalAffine h) Q R
      x₀ P₀ y xPrev PbarPrev xCurr PbarCurr
    s + gnStep P₀ Q R A_f A_h r =
      EuclideanSpace.sumEquivProd.symm (out.1, out.2.2.1) := by
  have hQ' : (Q + (analyticalAffine f (EuclideanSpace.sumEquivProd s).1 PbarPrev).2.2).PosDef :=
    by simpa [analyticalAffine_def] using hQ
  have hR' : (R + (analyticalAffine h (EuclideanSpace.sumEquivProd s).2 PbarCurr).2.2).PosDef :=
    by simpa [analyticalAffine_def] using hR
  have heq := add_gnStep_eq_difSingleStep_of_eval (analyticalAffine f) (analyticalAffine h)
    f h Q R x₀ y PbarPrev PbarCurr s hP₀ hQ' hR'
    (by simpa [analyticalAffine_def] using
      analyticalLinearization_eval_self f (EuclideanSpace.sumEquivProd s).1)
    (by simpa [analyticalAffine_def] using
      analyticalLinearization_eval_self h (EuclideanSpace.sumEquivProd s).2)
  simpa [analyticalAffine_def, add_zero] using heq

/-- Directional derivative of `twoStepJointLoss` along the Gauss–Newton step `gnStep` is
`-⟪grad, (Jᵀ J)⁻¹ grad⟫`. -/
theorem twoStepLoss_fderiv_gnStep_eq_neg
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) :
    let r := whitenedResidual f h P₀ Qtilde Rtilde x₀ y s
    let g := twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s
    let p := gnStep P₀ Qtilde Rtilde A_f A_h r
    innerSL ℝ g p =
      -⟪g, (jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹.toEuclideanLin g⟫ := by
  dsimp only
  rw [innerSL_apply_apply, gnStep,
    whitenedResidualJacobian_transpose_mul hP₀.posSemidef hQ.posSemidef hR.posSemidef]
  change ⟪twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s,
      -((jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h)⁻¹.toEuclideanLin
        (twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s))⟫ = _
  rw [inner_neg_right]

/-- Strict descent property of `gnStep`: whenever `p = gnStep ≠ 0`, the directional derivative
of `twoStepJointLoss` along `p` is strictly negative (`damped.tex`, lines 92–100). -/
theorem twoStepLoss_strict_descent
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny}
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    {A_f : Matrix nx nx ℝ} {A_h : Matrix ny nx ℝ}
    {s : EuclideanSpace ℝ (nx ⊕ nx)}
    (hf : HasFDerivAt f ⟨A_f.toEuclideanLin, continuous_toEuclideanLin A_f⟩
      (EuclideanSpace.sumEquivProd s).1)
    (hh : HasFDerivAt h ⟨A_h.toEuclideanLin, continuous_toEuclideanLin A_h⟩
      (EuclideanSpace.sumEquivProd s).2)
    (hp : gnStep P₀ Qtilde Rtilde A_f A_h
      (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s) ≠ 0) :
    fderiv ℝ (twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y) s
      (gnStep P₀ Qtilde Rtilde A_f A_h (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)) < 0 := by
  set g := twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s
  set H := jointTwoStepPrecision P₀ Qtilde Rtilde A_f A_h
  have hfd := (hasFDerivAt_twoStepJointLoss hP₀.posSemidef hQ.posSemidef hR.posSemidef
    x₀ y hf hh).fderiv
  rw [hfd, twoStepLoss_fderiv_gnStep_eq_neg f h hP₀ hQ hR x₀ y A_f A_h s]
  have hg : g ≠ 0 := by
    intro hg0
    apply hp
    dsimp only [gnStep]
    change -((whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h)ᵀ *
        whitenedResidualJacobian P₀ Qtilde Rtilde A_f A_h)⁻¹.toEuclideanLin g = 0
    rw [hg0, map_zero, neg_zero]
  have hHinv : H⁻¹.PosDef := (posDef_jointTwoStepPrecision A_f A_h hP₀ hQ hR).inv
  have hg' : g.ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
  have hpos : 0 < ⟪g, H⁻¹.toEuclideanLin g⟫ := by
    have hdot := hHinv.dotProduct_mulVec_pos hg'
    rw [star_trivial] at hdot
    rw [PiLp.inner_apply]
    simpa only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      dotProduct, mul_comm] using hdot
  exact neg_lt_zero.mpr hpos

/-- **Strong Wolfe & Armijo step-length existence** (`damped.tex`, lines 96–101): for globally
differentiable `f`, `h` and positive definite covariances, along any nonzero Gauss–Newton step `p`
there exists `α > 0` satisfying `Optimization.SatisfiesStrongWolfe` (hence `SatisfiesArmijo` and
strict objective decrease). -/
theorem exists_armijo_twoStepLoss
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny}
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx))
    (hp : gnStep P₀ Qtilde Rtilde
      (analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1)
      (analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2)
      (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s) ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    let A_f := analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1
    let A_h := analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2
    let p := gnStep P₀ Qtilde Rtilde A_f A_h (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)
    let φ : ℝ → ℝ := fun t ↦ twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y (s + t • p)
    ∃ α > 0, Optimization.SatisfiesStrongWolfe φ c₁ c₂ α ∧ φ α < φ 0 := by
  dsimp only
  set L := twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y
  set A_f := analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1
  set A_h := analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2
  set p := gnStep P₀ Qtilde Rtilde A_f A_h (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)
  have hdiffL : Differentiable ℝ L := fun z ↦
    (hasFDerivAt_twoStepJointLoss hP₀.posSemidef hQ.posSemidef hR.posSemidef x₀ y
      (analyticalLinearization_hasFDerivAt (hf _))
      (analyticalLinearization_hasFDerivAt (hh _))).differentiableAt
  have hdesc : fderiv ℝ L s p < 0 :=
    twoStepLoss_strict_descent hP₀ hQ hR x₀ y
      (analyticalLinearization_hasFDerivAt (hf _))
      (analyticalLinearization_hasFDerivAt (hh _)) hp
  obtain ⟨α, hα, hsw⟩ := Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow hdiffL
    (twoStepJointLoss_bddBelow f h hP₀.posSemidef hQ.posSemidef hR.posSemidef x₀ y s p)
    hdesc hc₁ hc₁_lt hc₁₂
  have hray : HasDerivAt (fun t : ℝ ↦ L (s + t • p)) (fderiv ℝ L s p) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ s + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add s
    exact (by simpa using (hdiffL s).hasFDerivAt : HasFDerivAt L (fderiv ℝ L s)
      (s + (0 : ℝ) • p)).comp_hasDerivAt 0 hr
  have hlt := hsw.satisfiesArmijo.lt_zero hc₁ (by rwa [hray.deriv])
  exact ⟨α, hα, hsw, hlt⟩

/-- **Finite-step geometric Armijo backtracking termination** (`alg:dampeddif`, `damped.tex`
lines 92–101): assuming only pointwise differentiability at `s`, for any `η > 1`, `c₁ ∈ (0, 1)`,
and nonzero Gauss–Newton step `p`, there exists `k : ℕ` such that `α = η⁻¹ ^ k` satisfies
`Optimization.SatisfiesArmijo` and strictly decreases `twoStepJointLoss`. -/
theorem exists_backtrack_pow_armijo_twoStepLoss
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx}
    {h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny}
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    {s : EuclideanSpace ℝ (nx ⊕ nx)}
    (hf : DifferentiableAt ℝ f (EuclideanSpace.sumEquivProd s).1)
    (hh : DifferentiableAt ℝ h (EuclideanSpace.sumEquivProd s).2)
    (hp : gnStep P₀ Qtilde Rtilde
      (analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1)
      (analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2)
      (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s) ≠ 0)
    {c₁ η : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hη : 1 < η) :
    let A_f := analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1
    let A_h := analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2
    let p := gnStep P₀ Qtilde Rtilde A_f A_h (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)
    let φ : ℝ → ℝ := fun t ↦ twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y (s + t • p)
    ∃ k : ℕ, Optimization.SatisfiesArmijo φ c₁ (η⁻¹ ^ k) ∧ φ (η⁻¹ ^ k) < φ 0 := by
  dsimp only
  set L := twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y
  set A_f := analyticalLinearizationMatrix f (EuclideanSpace.sumEquivProd s).1
  set A_h := analyticalLinearizationMatrix h (EuclideanSpace.sumEquivProd s).2
  set p := gnStep P₀ Qtilde Rtilde A_f A_h (whitenedResidual f h P₀ Qtilde Rtilde x₀ y s)
  set φ : ℝ → ℝ := fun t ↦ L (s + t • p)
  have hf' := analyticalLinearization_hasFDerivAt hf
  have hh' := analyticalLinearization_hasFDerivAt hh
  have hL : HasFDerivAt L (innerSL ℝ (twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s)) s :=
    hasFDerivAt_twoStepJointLoss hP₀.posSemidef hQ.posSemidef hR.posSemidef x₀ y hf' hh'
  have hray : HasDerivAt φ
      (innerSL ℝ (twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s) p) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ s + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add s
    exact (by simpa using hL : HasFDerivAt L _ (s + (0 : ℝ) • p)).comp_hasDerivAt 0 hr
  set d₀ := innerSL ℝ (twoStepLossGradVec f h P₀ Qtilde Rtilde x₀ y A_f A_h s) p
  have hd₀_neg : d₀ < 0 := by
    have hdesc := twoStepLoss_strict_descent hP₀ hQ hR x₀ y hf' hh' hp
    rwa [hL.fderiv] at hdesc
  have hslope : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[≠] 0) (𝓝 d₀) := by
    convert hray.tendsto_slope using 1
    ext t
    simp [slope_def_field]
  have hgap : d₀ < c₁ * d₀ := by nlinarith
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (φ t - φ 0) / t < c₁ * d₀ :=
    hslope.eventually (gt_mem_nhds hgap)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  have hη_pos : 0 < η := lt_trans zero_lt_one hη
  have hinv_nonneg : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hinv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have htend : Tendsto (fun k : ℕ ↦ η⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  have hα_pos : 0 < η⁻¹ ^ k := pow_pos (inv_pos.mpr hη_pos) k
  have hα_ne : η⁻¹ ^ k ≠ 0 := hα_pos.ne'
  have hmem : η⁻¹ ^ k ∈ Metric.ball 0 δ ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα_pos]; exact hk, hα_ne⟩
  have hq := hδ hmem
  have harm_le : φ (η⁻¹ ^ k) ≤ φ 0 + c₁ * (η⁻¹ ^ k) * d₀ := by
    have hmul := (div_lt_iff₀ hα_pos).mp hq
    linarith
  have harm : Optimization.SatisfiesArmijo φ c₁ (η⁻¹ ^ k) :=
    (Optimization.satisfiesArmijo_iff_of_hasDerivAt hray).mpr ⟨hα_pos, harm_le⟩
  exact ⟨k, harm, harm.lt_zero hc₁ (by rwa [hray.deriv])⟩

end GaussNewtonAndArmijo

end Papers.arxiv_2404_15359

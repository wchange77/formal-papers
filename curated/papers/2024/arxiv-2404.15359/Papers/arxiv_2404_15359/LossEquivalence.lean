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

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2404_15359.DynamicallyIteratedFilter

/-!
# Appendix B Loss Equivalence and Two-Step Least-Squares Objective

Formalization of Appendix B (`lossequivalence.tex`) and Section IV-A of Kullberg, Skoglund,
Skog, and
Hendeby, *Dynamically Iterated Filters: A unified framework for improved iterated filtering via
smoothing* (`arXiv:2404.15359`):

1. **Appendix B loss-equivalence algebra (`lossequivalence.tex`)**:
   joint-precision form `rtsSmoothingGain_eq_inv_jointPrecision_mul`, unconditional
   nonlinear-remainder expansion `combinedSteps_with_remainder`, affine exactness
   `combinedSteps_eq_of_affine`, Taylor small-`o` justification `combinedSteps_taylor_isLittleO`,
   and the `Qtilde` covariance mismatch witness `exists_lossequivalence_omega_mismatch`.
2. **Two-step loss and whitened residual**:
   weighted Mahalanobis squared norm `weightedNormSq`, two-step objective `twoStepLoss` /
   `twoStepJointLoss`, whitened residual `whitenedResidual`, and exact quadratic norm identity
   `norm_sq_whitenedResidual_eq_two_mul_twoStepLoss`.

## Main declarations

* `Papers.arxiv_2404_15359.rtsSmoothingGain_eq_inv_jointPrecision_mul`,
  `Papers.arxiv_2404_15359.combinedSteps_with_remainder`,
  `Papers.arxiv_2404_15359.combinedSteps_eq_of_affine`,
  `Papers.arxiv_2404_15359.combinedSteps_taylor_isLittleO`,
  `Papers.arxiv_2404_15359.exists_lossequivalence_omega_mismatch`.
* `Papers.arxiv_2404_15359.weightedNormSq`, `Papers.arxiv_2404_15359.twoStepLoss`,
  `Papers.arxiv_2404_15359.twoStepJointLoss`, `Papers.arxiv_2404_15359.whitenedResidual`,
  `Papers.arxiv_2404_15359.norm_sq_whitenedResidual_eq_two_mul_twoStepLoss`.

## Source correspondence

* `sections/lossequivalence.tex`: lines 1–117.
* `sections/damped.tex`: ,
  , , lines 71–78.

## Formalization Notes

* `lossequivalence.tex` (line 21): defines `Qtilde ≜ Q + Ω_h` instead of `Q + Ω_f` (disproved in
  `exists_lossequivalence_omega_mismatch`); lines 74–97 also invert `Fᵀ Qtilde⁻¹ F` in an
  intermediate step despite the cancellation holding unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open Asymptotics Filter MeasureTheory Matrix ProbabilityTheory Real
open scoped MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Appendix B Loss Equivalence and Remainder Tracking -/

section AppendixBLossEquivalence

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Joint-precision smoothing-gain identity (`lossequivalence.tex`, ):
when `Pfilt = kalmanMeasUpdateCov A_h Rtilde P₀`, the RTS smoothing gain equals
`(P₀⁻¹ + A_hᵀ * Rtilde⁻¹ * A_h + A_fᵀ * Qtilde⁻¹ * A_f)⁻¹ * A_fᵀ * Qtilde⁻¹`. -/
theorem rtsSmoothingGain_eq_inv_jointPrecision_mul
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosDef) (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef) :
    let PFilt := kalmanMeasUpdateCov A_h Rtilde P₀
    rtsSmoothingGain A_f Qtilde PFilt =
      (P₀⁻¹ + A_hᵀ * Rtilde⁻¹ * A_h + A_fᵀ * Qtilde⁻¹ * A_f)⁻¹ * A_fᵀ * Qtilde⁻¹ := by
  dsimp only
  have hPFilt : (kalmanMeasUpdateCov A_h Rtilde P₀).PosDef :=
    posDef_kalmanMeasUpdateCov_of_posDef A_h hP₀ hR
  rw [rtsSmoothingGain_eq_inv_precision_mul A_f hPFilt hQ,
    inv_kalmanMeasUpdateCov_eq_precision A_h hP₀ hR]

/-- **Unconditional combined smoothing step with explicit first-order remainder**
(`lossequivalence.tex`,  to ): substituting
the measurement update into the smoothing step gives the joint-precision step plus the explicit
linearization discrepancy `rem = f xPred - f xFilt - F (xPred - xFilt)`, with no invertibility
assumption on `F`. -/
theorem combinedSteps_with_remainder
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {Γ Λ : Matrix nx nx ℝ} (F Qtilde : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (hΓ : IsUnit Γ) (hΛ : IsUnit Λ) (hInv : Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F)
    (xPred xNext : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) :
    let xFilt := xPred + (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)
    let xSmooth := xFilt + (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xFilt)
    let rem := f xPred - f xFilt - F.toEuclideanLin (xPred - xFilt)
    xSmooth = xPred + (Λ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) +
      (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xPred + rem) := by
  dsimp only
  set xFilt := xPred + (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)
  set rem := f xPred - f xFilt - F.toEuclideanLin (xPred - xFilt)
  have hcancel : Γ * Hᵀ * Rtilde⁻¹ - Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹ =
      Λ * Hᵀ * Rtilde⁻¹ :=
    appendixB_cancellation_unconditional F Qtilde H Rtilde hΓ hΛ hInv
  have hdiff : xNext - f xFilt =
      (xNext - f xPred + rem) - (F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) := by
    have hxf : xPred - xFilt = -(Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) := by
      simp only [xFilt]; abel
    have hlin : (F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) =
        F.toEuclideanLin ((Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)) := by
      ext i
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hlin, show rem = f xPred - f xFilt - F.toEuclideanLin (xPred - xFilt) from rfl, hxf,
      map_neg]
    abel
  have hprod : (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin
        ((F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)) =
      (Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) := by
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  calc
    xFilt + (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xFilt)
        = xPred + (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) +
            ((Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xPred + rem) -
              (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin
                ((F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred))) := by
          rw [hdiff, map_sub]
    _ = xPred + (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xPred + rem) +
          ((Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) -
            (Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)) := by
          rw [hprod]; abel
    _ = xPred + (Λ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) +
          (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xPred + rem) := by
          have hsub : (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) -
                (Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) =
              (Λ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) := by
            ext i
            rw [← hcancel]
            simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
              Matrix.sub_mulVec]
          rw [hsub]; abel

/-- Exact  when `f` is affine (`f x = F x + b_f`): the Taylor remainder
vanishes identically (`rem = 0`). -/
theorem combinedSteps_eq_of_affine
    (F Qtilde : Matrix nx nx ℝ) (b_f : EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {Γ Λ : Matrix nx nx ℝ} (H : Matrix ny nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (hΓ : IsUnit Γ) (hΛ : IsUnit Λ) (hInv : Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F)
    (xPred xNext : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny) :
    let f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx := fun x ↦ F.toEuclideanLin x + b_f
    let xFilt := xPred + (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)
    let xSmooth := xFilt + (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xFilt)
    xSmooth = xPred + (Λ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred) +
      (Λ * Fᵀ * Qtilde⁻¹).toEuclideanLin (xNext - f xPred) := by
  dsimp only
  set f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx := fun x ↦ F.toEuclideanLin x + b_f
  set xFilt := xPred + (Γ * Hᵀ * Rtilde⁻¹).toEuclideanLin (y - h xPred)
  have hrem : f xPred - f xFilt - F.toEuclideanLin (xPred - xFilt) = 0 := by
    simp only [f, map_sub]; abel
  have hcomb := combinedSteps_with_remainder f h F Qtilde H Rtilde hΓ hΛ hInv xPred xNext y
  dsimp only at hcomb
  rwa [hrem, add_zero] at hcomb

/-- First-order small-`o` justification for the Taylor linearization step in `lossequivalence.tex`
(line 56): when `F` is the Fréchet Jacobian of `f` at `xFilt`, the discrepancy
`f xPred - f xFilt - F (xPred - xFilt)` is `o(xPred - xFilt)` as `xPred → xFilt`. -/
theorem combinedSteps_taylor_isLittleO
    {f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx} {F : Matrix nx nx ℝ}
    {xFilt : EuclideanSpace ℝ nx}
    (hf : HasFDerivAt f F.toEuclideanLin.toContinuousLinearMap xFilt) :
    (fun xPred ↦ f xPred - f xFilt - F.toEuclideanLin (xPred - xFilt)) =o[𝓝 xFilt]
      fun xPred ↦ xPred - xFilt :=
  hf.isLittleO

/-- Erratum witness (`lossequivalence.tex`, line 21): defining `Qtilde := Q + Ω_h` instead of
`Q + Ω_f` yields a different smoothing gain matrix whenever `Ω_h ≠ Ω_f`. -/
theorem exists_lossequivalence_omega_mismatch :
    ∃ (Q Ω_f Ω_h F P₀ : Matrix (Fin 1) (Fin 1) ℝ),
      Q.PosDef ∧ Ω_f.PosSemidef ∧ Ω_h.PosSemidef ∧ F = 1 ∧ P₀ = 1 ∧
        rtsSmoothingGain F (Q + Ω_h) P₀ ≠ rtsSmoothingGain F (Q + Ω_f) P₀ := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ω_f : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ω_h : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine ⟨Q, Ω_f, Ω_h, 1, 1, Matrix.PosDef.one, Matrix.PosSemidef.one,
    Matrix.PosSemidef.one.smul (by norm_num), rfl, rfl, ?_⟩
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  have hL : (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ + (Q + Ω_h)) =
      (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Ω_h]; norm_num
  have hR : (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ + (Q + Ω_f)) =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Ω_f]; norm_num
  have hinv4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0 = (4 : ℝ)⁻¹ := by
    have h4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp
    rw [h4]
    simp
  have hinv3 : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0 = (3 : ℝ)⁻¹ := by
    have h3 : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (3 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp
    rw [h3]
    simp
  simp only [rtsSmoothingGain_def] at h00
  rw [hL, hR] at h00
  simp only [Matrix.transpose_one, Matrix.one_mul] at h00
  rw [hinv4, hinv3] at h00
  norm_num at h00

end AppendixBLossEquivalence

/-! ### 2. Two-Step Loss Function and Whitened Residual -/

section LossAndResidual

variable {nx ny nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]
  [Fintype nz] [DecidableEq nz]

/-- Weighted squared Mahalanobis norm `‖v‖_S² = vᵀ S⁻¹ v = ⟪v, S⁻¹ v⟫` (`damped.tex`, line 21). -/
noncomputable def weightedNormSq (S : Matrix nz nz ℝ) (v : EuclideanSpace ℝ nz) : ℝ :=
  ⟪v, S⁻¹.toEuclideanLin v⟫

/-- Definitional unfolding of `weightedNormSq`. -/
lemma weightedNormSq_def (S : Matrix nz nz ℝ) (v : EuclideanSpace ℝ nz) :
    weightedNormSq S v = ⟪v, S⁻¹.toEuclideanLin v⟫ := rfl

/-- Explicit `dotProduct` evaluation of `weightedNormSq S v`. -/
lemma weightedNormSq_eq_dotProduct (S : Matrix nz nz ℝ) (v : EuclideanSpace ℝ nz) :
    weightedNormSq S v = v.ofLp ⬝ᵥ (S⁻¹ *ᵥ v.ofLp) := by
  rw [weightedNormSq_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nonnegativity of `weightedNormSq S v` whenever `S` is positive semidefinite. -/
theorem weightedNormSq_nonneg {S : Matrix nz nz ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ nz) : 0 ≤ weightedNormSq S v := by
  rw [weightedNormSq_eq_dotProduct]
  simpa [star_trivial] using hS.inv.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `weightedNormSq S v` when `S ≻ 0` and `v ≠ 0`. -/
theorem weightedNormSq_pos {S : Matrix nz nz ℝ} (hS : S.PosDef) {v : EuclideanSpace ℝ nz}
    (hv : v ≠ 0) : 0 < weightedNormSq S v := by
  rw [weightedNormSq_eq_dotProduct]
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa [star_trivial] using hS.inv.dotProduct_mulVec_pos hv'

/-- Two-step DIF Gauss–Newton objective `\mathcal{L}(x_{k-1}, x_k)`:
`2⁻¹ * (‖xPrev - x₀‖²_{P₀} + ‖y - h xCurr‖²_{Rtilde} + ‖xCurr - f xPrev‖²_{Qtilde})`. -/
noncomputable def twoStepLoss
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (xPrev xCurr : EuclideanSpace ℝ nx) : ℝ :=
  2⁻¹ * (weightedNormSq P₀ (xPrev - x₀) +
    weightedNormSq Rtilde (y - h xCurr) +
    weightedNormSq Qtilde (xCurr - f xPrev))

/-- Definitional unfolding of `twoStepLoss`. -/
lemma twoStepLoss_def
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (xPrev xCurr : EuclideanSpace ℝ nx) :
    twoStepLoss f h P₀ Qtilde Rtilde x₀ y xPrev xCurr =
      2⁻¹ * (weightedNormSq P₀ (xPrev - x₀) +
        weightedNormSq Rtilde (y - h xCurr) +
        weightedNormSq Qtilde (xCurr - f xPrev)) := rfl

/-- Joint-vector form of `twoStepLoss` on `s : EuclideanSpace ℝ (nx ⊕ nx)`. -/
noncomputable def twoStepJointLoss
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) : ℝ :=
  twoStepLoss f h P₀ Qtilde Rtilde x₀ y
    (EuclideanSpace.sumEquivProd s).1 (EuclideanSpace.sumEquivProd s).2

/-- Definitional unfolding of `twoStepJointLoss`. -/
lemma twoStepJointLoss_def
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) :
    twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y s =
      twoStepLoss f h P₀ Qtilde Rtilde x₀ y
        (EuclideanSpace.sumEquivProd s).1 (EuclideanSpace.sumEquivProd s).2 := rfl

/-- Nonnegativity of `twoStepLoss` when `P₀`, `Qtilde`, `Rtilde` are positive semidefinite. -/
theorem twoStepLoss_nonneg
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (xPrev xCurr : EuclideanSpace ℝ nx) :
    0 ≤ twoStepLoss f h P₀ Qtilde Rtilde x₀ y xPrev xCurr := by
  rw [twoStepLoss_def]
  exact mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (weightedNormSq_nonneg hP₀ _) (weightedNormSq_nonneg hR _))
      (weightedNormSq_nonneg hQ _))

/-- Nonnegativity of `twoStepJointLoss` when `P₀`, `Qtilde`, `Rtilde` are positive
semidefinite. -/
theorem twoStepJointLoss_nonneg
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) :
    0 ≤ twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y s :=
  twoStepLoss_nonneg f h hP₀ hQ hR x₀ y _ _

/-- Lower boundedness of `twoStepJointLoss` along any ray. -/
theorem twoStepJointLoss_bddBelow
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s p : EuclideanSpace ℝ (nx ⊕ nx)) :
    BddBelow ((fun t : ℝ ↦ twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y (s + t • p)) ''
      Set.Ici 0) :=
  ⟨0, by rintro _ ⟨t, _, rfl⟩; exact twoStepJointLoss_nonneg f h hP₀ hQ hR x₀ y _⟩

/-- Whitened nonlinear least-squares residual `r(s)` (`damped.tex`, lines 71–77):
`[P₀⁻¹/² (x_{k-1} - x₀), Rtilde⁻¹/² (y - h x_k), Qtilde⁻¹/² (x_k - f x_{k-1})]`. -/
noncomputable def whitenedResidual
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    (P₀ Qtilde : Matrix nx nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) : EuclideanSpace ℝ (nx ⊕ (ny ⊕ nx)) :=
  let p := EuclideanSpace.sumEquivProd s
  let r₁ := (CFC.sqrt P₀⁻¹).toEuclideanLin (p.1 - x₀)
  let r₂ := (CFC.sqrt Rtilde⁻¹).toEuclideanLin (y - h p.2)
  let r₃ := (CFC.sqrt Qtilde⁻¹).toEuclideanLin (p.2 - f p.1)
  EuclideanSpace.sumEquivProd.symm (r₁, EuclideanSpace.sumEquivProd.symm (r₂, r₃))

lemma cfc_sqrt_inv_sq_eq {S : Matrix nz nz ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S⁻¹)ᵀ * CFC.sqrt S⁻¹ = S⁻¹ := by
  have hW : 0 ≤ CFC.sqrt S⁻¹ := CFC.sqrt_nonneg S⁻¹
  have hWT : (CFC.sqrt S⁻¹)ᵀ = CFC.sqrt S⁻¹ :=
    hW.posSemidef.isHermitian.isSymm.eq
  rw [hWT, CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.nonneg]

private lemma norm_sq_cfc_sqrt_inv {S : Matrix nz nz ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ nz) :
    ‖(CFC.sqrt S⁻¹).toEuclideanLin v‖ ^ 2 = weightedNormSq S v := by
  rw [← real_inner_self_eq_norm_sq, weightedNormSq_def]
  set W := CFC.sqrt S⁻¹
  have hinner : ⟪W.toEuclideanLin v, W.toEuclideanLin v⟫ =
      ⟪v, (Wᵀ * W).toEuclideanLin v⟫ := by
    have hL : ⟪W.toEuclideanLin v, W.toEuclideanLin v⟫ = (W *ᵥ v.ofLp) ⬝ᵥ (W *ᵥ v.ofLp) := by
      rw [PiLp.inner_apply]
      rfl
    have hR : ⟪v, (Wᵀ * W).toEuclideanLin v⟫ = v.ofLp ⬝ᵥ ((Wᵀ * W) *ᵥ v.ofLp) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hL, hR]
    calc
      (W *ᵥ v.ofLp) ⬝ᵥ (W *ᵥ v.ofLp)
          = (W *ᵥ v.ofLp) ᵥ* W ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (Wᵀ *ᵥ (W *ᵥ v.ofLp)) ⬝ᵥ v.ofLp := by rw [← Matrix.mulVec_transpose]
      _ = ((Wᵀ * W) *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ ((Wᵀ * W) *ᵥ v.ofLp) := dotProduct_comm _ _
  rw [hinner, cfc_sqrt_inv_sq_eq hS]

private lemma norm_sq_sumEquivProd_symm {α β : Type*} [Fintype α] [Fintype β]
    (a : EuclideanSpace ℝ α) (b : EuclideanSpace ℝ β) :
    ‖EuclideanSpace.sumEquivProd.symm (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
  rfl

/-- Exact quadratic identity (, `damped.tex` lines 71–77):
`‖r(s)‖² = 2 * \mathcal{L}(s)`. -/
theorem norm_sq_whitenedResidual_eq_two_mul_twoStepLoss
    (f : EuclideanSpace ℝ nx → EuclideanSpace ℝ nx)
    (h : EuclideanSpace ℝ nx → EuclideanSpace ℝ ny)
    {P₀ Qtilde : Matrix nx nx ℝ} {Rtilde : Matrix ny ny ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Qtilde.PosSemidef) (hR : Rtilde.PosSemidef)
    (x₀ : EuclideanSpace ℝ nx) (y : EuclideanSpace ℝ ny)
    (s : EuclideanSpace ℝ (nx ⊕ nx)) :
    ‖whitenedResidual f h P₀ Qtilde Rtilde x₀ y s‖ ^ 2 =
      2 * twoStepJointLoss f h P₀ Qtilde Rtilde x₀ y s := by
  rw [whitenedResidual, norm_sq_sumEquivProd_symm, norm_sq_sumEquivProd_symm,
    norm_sq_cfc_sqrt_inv hP₀, norm_sq_cfc_sqrt_inv hR, norm_sq_cfc_sqrt_inv hQ,
    twoStepJointLoss_def, twoStepLoss_def]
  ring

end LossAndResidual

end Papers.arxiv_2404_15359

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2503_12295.LeastSquaresGD
public import Papers.arxiv_2503_12295.ZeroGradientRecovery

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Constructive Counterexamples (`arXiv:2503.12295v1`)

Constructive, genuine-carrier counterexamples proving every mathematical discrepancy found in the
compiled TeX source of `arXiv:2503.12295v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».erratum_symmetric_not_gram`: `-1 : Matrix (Fin D) (Fin D) ℝ` (`1 ≤ D`)
  is symmetric (`IsHermitian`) yet not positive semidefinite and not of the form `Aᵀ * A`
  (`∑ j, vecMulVec (A j) (A j)`), refuting Claim 2 of `appendix/constructions.tex:541-548`.
* `Papers.«arxiv-2503.12295».erratum_multivar_jackson`: `f(x) = x 0 * x 1` on `[-1, 1]^2` is
  `C^∞` with vanishing unmixed `k`-th partial derivatives for all `k ≥ 2`, yet cannot be
  approximated to error `< 1` by degree-`≤ 1` polynomials (`multivarPolySpace 2 1`), refuting
  `thm:multivar-jacksonsTheorem` and `cor:kl-smooth-error-multivar` (`definitions.tex:109-194`).
* `Papers.«arxiv-2503.12295».anisoCounterWBar`,
  `Papers.«arxiv-2503.12295».anisoCounterLayer`,
  `Papers.«arxiv-2503.12295».erratum_exactly_linear_requires_isotropy`: explicit `2 × 2` stationary
  counterexample on `anisoSymMeasure` satisfying all stated hypotheses of `thm: exactly-linear`
  (`statements.tex:35-38, 394-516`) except row-wise isotropy, yet failing to recover `linearPrim`.
* `Papers.«arxiv-2503.12295».erratum_not_assumption_loss_bounded`: on `SatisfiesNotAssumption`
  (`statements.tex:893-944`), `expectedSqLoss` is constant and converges to `C` (not `+∞`) along
  the unbounded injective parameter families `notAssumptionKernelFamily` and
  `notAssumptionWeightFamily`.
-/

public section

namespace Papers.arxiv_2503_12295

open MeasureTheory Matrix Filter
open scoped Topology

/-! ### 1. Erratum 1: Real Symmetric Matrices Need Not Be Gram Sums (`constructions.tex:541-548`) -/

/-- For every `1 ≤ D` and every `N : ℕ`, `-(1 : Matrix (Fin D) (Fin D) ℝ)` is symmetric
(`Mᵀ = M` and `M.IsHermitian`), yet not positive semidefinite and not expressible as `Aᵀ * A` or
`∑ j, Matrix.vecMulVec (A j) (A j)` for any `A : Matrix (Fin N) (Fin D) ℝ`. -/
theorem erratum_symmetric_not_gram {D : ℕ} (hD : 1 ≤ D) (N : ℕ) :
    (-(1 : Matrix (Fin D) (Fin D) ℝ))ᵀ = -(1 : Matrix (Fin D) (Fin D) ℝ) ∧
      (-(1 : Matrix (Fin D) (Fin D) ℝ)).IsHermitian ∧
      ¬ (-(1 : Matrix (Fin D) (Fin D) ℝ)).PosSemidef ∧
      (∀ A : Matrix (Fin N) (Fin D) ℝ, Aᵀ * A ≠ -(1 : Matrix (Fin D) (Fin D) ℝ)) ∧
      (∀ A : Matrix (Fin N) (Fin D) ℝ,
        (∑ j : Fin N, Matrix.vecMulVec (A j) (A j)) ≠ -(1 : Matrix (Fin D) (Fin D) ℝ)) := by
  have htr : (-(1 : Matrix (Fin D) (Fin D) ℝ))ᵀ = -(1 : Matrix (Fin D) (Fin D) ℝ) := by
    rw [Matrix.transpose_neg, Matrix.transpose_one]
  have hherm : (-(1 : Matrix (Fin D) (Fin D) ℝ)).IsHermitian := Matrix.isHermitian_one.neg
  have hgram : ∀ A : Matrix (Fin N) (Fin D) ℝ,
      Aᵀ * A ≠ -(1 : Matrix (Fin D) (Fin D) ℝ) := fun A h ↦ by
    let i₀ : Fin D := ⟨0, hD⟩
    have h00 := congrFun (congrFun h i₀) i₀
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    have hsum : (∑ k : Fin N, Aᵀ i₀ k * A k i₀) = ∑ k : Fin N, (A k i₀) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, sq]
    have hnonneg : 0 ≤ ∑ k : Fin N, (A k i₀) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hpsd : ¬ (-(1 : Matrix (Fin D) (Fin D) ℝ)).PosSemidef := fun h ↦ by
    let i₀ : Fin D := ⟨0, hD⟩
    let x : Fin D → ℝ := Pi.single i₀ 1
    have hdot := h.dotProduct_mulVec_nonneg x
    have hstar : star x = x := by ext i; simp
    have hmul : (-(1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x = -x := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    have hx0 : x i₀ = 1 := Pi.single_eq_same i₀ 1
    rw [hstar, hmul, dotProduct_neg, dotProduct_single, hx0, mul_one] at hdot
    linarith
  refine ⟨htr, hherm, hpsd, hgram, fun A hsum ↦ ?_⟩
  rw [← transpose_mul_self_eq_sum_vecMulVec] at hsum
  exact hgram A hsum

/-! ### 2. Erratum 2: Unmixed Smoothness vs. Multivariate Jackson's Theorem (`definitions.tex`) -/

private theorem iteratedDerivWithin_const_mul_id_eq_zero {c : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDerivWithin k (fun t : ℝ ↦ c * t) (Set.Icc (-1 : ℝ) 1) z = 0 := by
  let s : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have hderiv : Set.EqOn (derivWithin (fun t : ℝ ↦ c * t) s) (fun _ ↦ c) s := fun y hy ↦ by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ c * t) c s y := by
      simpa using ((hasDerivAt_id y).const_mul c).hasDerivWithinAt
    exact h1.derivWithin (hs y hy)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 = (m + 1) + 1 by omega, iteratedDerivWithin_succ']
  have hev : iteratedDerivWithin (m + 1) (derivWithin (fun t : ℝ ↦ c * t) s) s =ᶠ[𝓝[s] z]
      iteratedDerivWithin (m + 1) (fun _ ↦ c) s :=
    (hderiv.eventuallyEq_nhdsWithin (a := z)).iteratedDerivWithin (m + 1)
  rw [hev.self_of_nhdsWithin hz, iteratedDerivWithin_const]
  simp

/-- The bilinear polynomial `f(x) = x 0 * x 1` on `[-1, 1]^2` is `C^∞` and satisfies
`IsMultivarUnmixedSmooth k 0 f` (all unmixed `k`-th coordinate derivatives vanish identically) for
every `k ≥ 2`, yet cannot be approximated within `< 1` on `unitCube 2` by any polynomial in
`multivarPolySpace 2 1`, refuting `thm:multivar-jacksonsTheorem` (`definitions.tex:109-119`) and
`cor:kl-smooth-error-multivar` (`definitions.tex:168-194`). -/
theorem erratum_multivar_jackson :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    ContDiffOn ℝ ⊤ f (unitCube 2) ∧
      (∀ k : ℕ, 2 ≤ k → IsMultivarUnmixedSmooth k 0 f) ∧
      (∀ P ∈ multivarPolySpace 2 1, ∃ x ∈ unitCube 2, 1 ≤ |f x - MvPolynomial.eval x P|) := by
  intro f
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hsmooth : ContDiff ℝ ⊤ f := h0.mul h1
  have hTop : ContDiffOn ℝ ⊤ f (unitCube 2) := hsmooth.contDiffOn
  have hUnmixed : ∀ k : ℕ, 2 ≤ k → IsMultivarUnmixedSmooth k 0 f := fun k hk ↦ by
    rw [isMultivarUnmixedSmooth_iff]
    refine ⟨(hsmooth.of_le le_top).contDiffOn, fun m x hx ↦ ?_⟩
    have hslice : coordSlice f x m =
        fun t : ℝ ↦ (if m = 0 then x 1 else x 0) * t := by
      ext t; fin_cases m
      · simp [coordSlice_apply, f, mul_comm]
      · simp [coordSlice_apply, f]
    rw [hslice, iteratedDerivWithin_const_mul_id_eq_zero hk ((mem_unitCube_iff.mp hx) m), abs_zero]
  refine ⟨hTop, hUnmixed, fun P hP ↦ ?_⟩
  have hdeg : P.totalDegree ≤ 1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 P).mp hP
  let c₁ : Fin 2 → ℝ := fun _ ↦ 1
  let c₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let c₃ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let c₄ : Fin 2 → ℝ := fun _ ↦ -1
  have hc₁ : c₁ ∈ unitCube 2 := mem_unitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c₁]
  have hc₂ : c₂ ∈ unitCube 2 := mem_unitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c₂]
  have hc₃ : c₃ ∈ unitCube 2 := mem_unitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c₃]
  have hc₄ : c₄ ∈ unitCube 2 := mem_unitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c₄]
  have hprod (d : Fin 2 →₀ ℕ) (x : Fin 2 → ℝ) :
      (∏ i ∈ d.support, x i ^ d i) = x 0 ^ d 0 * x 1 ^ d 1 := by
    rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero], Fin.prod_univ_two]
  have haltP : MvPolynomial.eval c₁ P - MvPolynomial.eval c₂ P -
      MvPolynomial.eval c₃ P + MvPolynomial.eval c₄ P = 0 := by
    simp only [MvPolynomial.eval_eq, hprod]
    have hcomb : (∑ m ∈ P.support, P.coeff m * (c₁ 0 ^ m 0 * c₁ 1 ^ m 1)) -
        (∑ m ∈ P.support, P.coeff m * (c₂ 0 ^ m 0 * c₂ 1 ^ m 1)) -
        (∑ m ∈ P.support, P.coeff m * (c₃ 0 ^ m 0 * c₃ 1 ^ m 1)) +
        (∑ m ∈ P.support, P.coeff m * (c₄ 0 ^ m 0 * c₄ 1 ^ m 1)) =
        ∑ m ∈ P.support, P.coeff m * (1 ^ m 0 * 1 ^ m 1 - 1 ^ m 0 * (-1) ^ m 1 -
          (-1) ^ m 0 * 1 ^ m 1 + (-1) ^ m 0 * (-1) ^ m 1) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c₁, c₂, c₃, c₄]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]; ring
    rw [hcomb]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsum_le : m 0 + m 1 ≤ 1 := by
      have h1 := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
      exact le_trans h1 hdeg
    rcases (by omega : m 0 = 0 ∨ m 1 = 0) with hm0 | hm1 <;>
      [rw [hm0, pow_zero, pow_zero]; rw [hm1, pow_zero, pow_zero]] <;> ring
  have haltF : f c₁ - f c₂ - f c₃ + f c₄ = 4 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, c₁, c₂, c₃, c₄, ↓reduceIte, h10]; norm_num
  by_contra hlt
  push Not at hlt
  have h1 := (abs_lt.mp (hlt c₁ hc₁)).2
  have h2 := (abs_lt.mp (hlt c₂ hc₂)).1
  have h3 := (abs_lt.mp (hlt c₃ hc₃)).1
  have h4 := (abs_lt.mp (hlt c₄ hc₄)).2
  linarith

/-! ### 3. Erratum 3: Exact Linear Recovery Fails Without Row-Wise Isotropy (`statements.tex`) -/

/-- Target matrix `WBar ∈ ℝ^{2 × 2}` (`[[17, 17], [4√14, 4√14]]`) for the anisotropic stationary
counterexample to `thm: exactly-linear`. -/
noncomputable def anisoCounterWBar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 17 else 4 * Real.sqrt 14

theorem anisoCounterWBar_def :
    anisoCounterWBar = Matrix.of fun i _ ↦ if i = 0 then 17 else 4 * Real.sqrt 14 := by rfl

@[simp, grind =] theorem anisoCounterWBar_apply (i j : Fin 2) :
    anisoCounterWBar i j = if i = 0 then 17 else 4 * Real.sqrt 14 := by rfl

/-- Stationary non-degenerate `BaseConvLayer 2 2` parameter tuple on `anisoSymMeasure` with
`W = [[-7, -7], [√14, √14]]`, `B₁ = 0`, `H = 0`, and `B₂ = [[1, 1], [-2, -2]]`. -/
noncomputable def anisoCounterLayer : BaseConvLayer 2 2 where
  W := Matrix.of fun ℓ _ ↦ if ℓ = 0 then -7 else Real.sqrt 14
  B₁ := 0
  H := 0
  B₂ := Matrix.of fun i _ ↦ if i = 0 then 1 else -2

theorem anisoCounterLayer_def :
    anisoCounterLayer =
      { W := Matrix.of fun ℓ _ ↦ if ℓ = 0 then -7 else Real.sqrt 14
        B₁ := 0
        H := 0
        B₂ := Matrix.of fun i _ ↦ if i = 0 then 1 else -2 } := by rfl

@[simp, grind =] theorem anisoCounterLayer_W (ℓ j : Fin 2) :
    anisoCounterLayer.W ℓ j = if ℓ = 0 then -7 else Real.sqrt 14 := by rfl
@[simp, grind =] theorem anisoCounterLayer_B₁ : anisoCounterLayer.B₁ = 0 := by rfl
@[simp, grind =] theorem anisoCounterLayer_H : anisoCounterLayer.H = 0 := by rfl
@[simp, grind =] theorem anisoCounterLayer_B₂ (i j : Fin 2) :
    anisoCounterLayer.B₂ i j = if i = 0 then 1 else -2 := by rfl

/-- Counterexample to unpatched `thm: exactly-linear` (`statements.tex:35-38, 394-516`): on
`μU = anisoSymMeasure` and `μE = symFourMeasure 2 2`, `anisoCounterLayer` satisfies
`IsMomentSymmetricPos μU`, `IsZeroMeanNoise μE`, `IsNondegColumnWeights`, `IsLinearColAligned`, and
vanishing of all four expected gradients (`W, K, B₁, B₂`), while violating
`IsRowIsotropicSecondMoment μU` and failing to recover `linearPrim anisoCounterWBar`. -/
theorem erratum_exactly_linear_requires_isotropy (hc : 0 + 2 ≤ 2) :
    IsMomentSymmetricPos anisoSymMeasure ∧
      IsZeroMeanNoise (symFourMeasure 2 2) ∧
      ¬ IsRowIsotropicSecondMoment anisoSymMeasure ∧
      IsNondegColumnWeights 0 2 hc anisoCounterLayer ∧
      IsLinearColAligned 0 2 hc anisoCounterLayer.W anisoCounterWBar ∧
      (∀ ℓ j, expectedGradW anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
        (linearPrim anisoCounterWBar) 0 hc ℓ j = 0) ∧
      (∀ k j, expectedGradK anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
        (linearPrim anisoCounterWBar) 0 hc k j = 0) ∧
      (∀ i j, expectedGradB₁ anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
        (linearPrim anisoCounterWBar) 0 hc i j = 0) ∧
      (∀ i j, expectedGradB₂ anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
        (linearPrim anisoCounterWBar) 0 hc i j = 0) ∧
      (∃ u : Matrix (Fin 2) (Fin 2) ℝ,
        bcTruncZ anisoCounterLayer u 0 2 hc ≠ linearPrim anisoCounterWBar u) := by
  have hU := isMomentSymmetricPos_anisoSymMeasure
  have hE := isZeroMeanNoise_symFourMeasure 2 2
  have hNotIso := not_isRowIsotropicSecondMoment_anisoSymMeasure
  have hMem := hU.memLp_linearPrim anisoCounterWBar
  have hj0 (j : Fin 2) : colShift 0 hc j = j := Fin.ext (Nat.add_zero j.1)
  have hsq14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hθ : IsNondegColumnWeights 0 2 hc anisoCounterLayer := by
    rw [isNondegColumnWeights_iff]
    refine ⟨rfl, fun j ↦ ⟨Or.inr ⟨0, ?_⟩, ⟨0, ?_⟩⟩⟩ <;> simp [hj0]
  have hAlign : IsLinearColAligned 0 2 hc anisoCounterLayer.W anisoCounterWBar := by
    rw [isLinearColAligned_iff]; intro j
    refine ⟨?_, ⟨0, by simp [hj0]⟩⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hj0, Fin.sum_univ_two, anisoCounterLayer_W, anisoCounterWBar_apply, Fin.isValue,
      ↓reduceIte, h10]
    nlinarith [hsq14]
  have hgW : ∀ ℓ j, expectedGradW anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
      (linearPrim anisoCounterWBar) 0 hc ℓ j = 0 := fun ℓ j ↦ by
    rw [← hj0 j, expectedGradW_colShift_eq hU hE anisoCounterLayer (linearPrim anisoCounterWBar)
      hMem 0 hc ℓ j]
    have hterm (i : Fin 2) :
        2 * ((∫ u, bcTruncZ anisoCounterLayer u 0 2 hc i j *
            deriv (fun t ↦ bcTruncZ (updateW anisoCounterLayer ℓ (colShift 0 hc j) t)
              u 0 2 hc i j) (anisoCounterLayer.W ℓ (colShift 0 hc j)) ∂anisoSymMeasure) -
          (∫ u, linearPrim anisoCounterWBar u i j *
            deriv (fun t ↦ bcTruncZ (updateW anisoCounterLayer ℓ (colShift 0 hc j) t)
              u 0 2 hc i j) (anisoCounterLayer.W ℓ (colShift 0 hc j)) ∂anisoSymMeasure)) =
          2 * ((anisoCounterLayer.B₂ i j) ^ 2 * anisoCounterLayer.W ℓ j *
              (∫ u, (u i ℓ) ^ 2 ∂anisoSymMeasure) -
            anisoCounterLayer.B₂ i j * anisoCounterWBar ℓ j *
              (∫ u, (u i ℓ) ^ 2 ∂anisoSymMeasure)) := by
      have h1 := expected_Z_mul_deriv_W hU anisoCounterLayer_B₁ 0 2 hc i j ℓ
      simp only [hj0, anisoCounterLayer_H, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at h1
      have h2 := expected_linearPrim_mul_deriv_W hU anisoCounterLayer hc anisoCounterWBar i j ℓ
      simp_rw [hj0, linearPrim_apply]
      rw [h1, h2]
    simp_rw [hterm, Fin.sum_univ_two, integral_anisoSymMeasure_sq]
    fin_cases ℓ <;> fin_cases j <;> simp <;> nlinarith [hsq14]
  have hgK : ∀ k j, expectedGradK anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
      (linearPrim anisoCounterWBar) 0 hc k j = 0 := fun k j ↦ by
    rw [← hj0 j, expectedGradK_colShift_eq hU hE anisoCounterLayer (linearPrim anisoCounterWBar)
      hMem 0 hc k j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : (∫ u, bcTruncZ anisoCounterLayer u 0 2 hc i j *
        deriv (fun t ↦ bcTruncZ (updateK anisoCounterLayer k (colShift 0 hc j) t) u 0 2 hc i j)
          (anisoCounterLayer.H k (colShift 0 hc j)) ∂anisoSymMeasure) = 0 := by
      by_cases hk : k.1 ≤ i.1
      · rw [expected_Z_mul_deriv_K_of_le hU anisoCounterLayer_B₁ 0 2 hc i k j hk,
          anisoCounterLayer_H, Matrix.zero_apply, zero_mul]
      · exact expected_Z_mul_deriv_K_of_gt anisoCounterLayer 0 2 hc i k j (Nat.lt_of_not_ge hk)
    have h2 : (∫ u, linearPrim anisoCounterWBar u i j *
        deriv (fun t ↦ bcTruncZ (updateK anisoCounterLayer k (colShift 0 hc j) t) u 0 2 hc i j)
          (anisoCounterLayer.H k (colShift 0 hc j)) ∂anisoSymMeasure) = 0 := by
      simp_rw [hj0, linearPrim_apply]
      exact expected_linearPrim_mul_deriv_K hU anisoCounterLayer_B₁ hc anisoCounterWBar i k j
    rw [h1, h2, sub_self, mul_zero]
  have hgB₁ : ∀ i j, expectedGradB₁ anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
      (linearPrim anisoCounterWBar) 0 hc i j = 0 := fun i j ↦ by
    rw [← hj0 j, expectedGradB₁_colShift_eq hU hE anisoCounterLayer (linearPrim anisoCounterWBar)
      hMem 0 hc i j]
    have hd (u : Matrix (Fin 2) (Fin 2) ℝ) :
        deriv (fun t ↦ bcTruncZ (updateB₁ anisoCounterLayer i (colShift 0 hc j) t) u 0 2 hc i j)
          (anisoCounterLayer.B₁ i (colShift 0 hc j)) = anisoCounterLayer.B₂ i j := by
      refine (deriv_bcTruncZ_B₁_eq anisoCounterLayer u 0 2 hc i j).trans ?_
      rw [deriv_gateBranch_B₁, mul_one, convBranch_eq_sum, hj0, anisoCounterLayer_H]
      simp [Matrix.zero_apply]
    have h1 : (∫ u, bcTruncZ anisoCounterLayer u 0 2 hc i j *
        deriv (fun t ↦ bcTruncZ (updateB₁ anisoCounterLayer i (colShift 0 hc j) t) u 0 2 hc i j)
          (anisoCounterLayer.B₁ i (colShift 0 hc j)) ∂anisoSymMeasure) = 0 := by
      have hexp : (fun u ↦ bcTruncZ anisoCounterLayer u 0 2 hc i j *
          deriv (fun t ↦ bcTruncZ (updateB₁ anisoCounterLayer i (colShift 0 hc j) t) u 0 2 hc i j)
            (anisoCounterLayer.B₁ i (colShift 0 hc j))) = fun u ↦
          (anisoCounterLayer.W 0 j * (anisoCounterLayer.B₂ i j) ^ 2) * u i 0 +
            (anisoCounterLayer.W 1 j * (anisoCounterLayer.B₂ i j) ^ 2) * u i 1 := by
        funext u; rw [hd u, bcTruncZ_apply_eq, hj0, anisoCounterLayer_B₁, anisoCounterLayer_H]
        simp only [Matrix.zero_apply, add_zero, zero_mul, Finset.sum_const_zero, zero_add,
          Fin.sum_univ_two]
        ring
      rw [hexp, integral_add ((hU.integrable_entry i 0).const_mul _)
        ((hU.integrable_entry i 1).const_mul _), integral_const_mul, integral_const_mul,
        hU.integral_entry_eq_zero, hU.integral_entry_eq_zero]
      simp
    have h2 : (∫ u, linearPrim anisoCounterWBar u i j *
        deriv (fun t ↦ bcTruncZ (updateB₁ anisoCounterLayer i (colShift 0 hc j) t) u 0 2 hc i j)
          (anisoCounterLayer.B₁ i (colShift 0 hc j)) ∂anisoSymMeasure) = 0 := by
      have hexp : (fun u ↦ linearPrim anisoCounterWBar u i j *
          deriv (fun t ↦ bcTruncZ (updateB₁ anisoCounterLayer i (colShift 0 hc j) t) u 0 2 hc i j)
            (anisoCounterLayer.B₁ i (colShift 0 hc j))) = fun u ↦
          (anisoCounterWBar 0 j * anisoCounterLayer.B₂ i j) * u i 0 +
            (anisoCounterWBar 1 j * anisoCounterLayer.B₂ i j) * u i 1 := by
        funext u; rw [hd u, linearPrim_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hexp, integral_add ((hU.integrable_entry i 0).const_mul _)
        ((hU.integrable_entry i 1).const_mul _), integral_const_mul, integral_const_mul,
        hU.integral_entry_eq_zero, hU.integral_entry_eq_zero]
      simp
    rw [h1, h2, sub_self, mul_zero]
  have hgB₂ : ∀ i j, expectedGradB₂ anisoSymMeasure (symFourMeasure 2 2) anisoCounterLayer
      (linearPrim anisoCounterWBar) 0 hc i j = 0 := fun i j ↦ by
    rw [← hj0 j, expectedGradB₂_colShift_eq hU hE anisoCounterLayer (linearPrim anisoCounterWBar)
      hMem 0 hc i j]
    have h1 := expected_Z_mul_deriv_B₂ hU anisoCounterLayer_B₁ 0 2 hc i j
    have h2 := expected_linearPrim_mul_deriv_B₂ hU anisoCounterLayer_B₁ hc anisoCounterWBar i j
    simp_rw [hj0, linearPrim_apply]
    rw [hj0] at h1; rw [h1, h2]
    simp only [Fin.sum_univ_two, integral_anisoSymMeasure_sq]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hsq14]
  have hne : ∃ u : Matrix (Fin 2) (Fin 2) ℝ,
      bcTruncZ anisoCounterLayer u 0 2 hc ≠ linearPrim anisoCounterWBar u := by
    let u₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    refine ⟨u₀, fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    rw [bcTruncZ_apply_eq, linearPrim_apply, Matrix.mul_apply, hj0] at h00
    simp [u₀, Fin.sum_univ_two] at h00
    norm_num at h00
  exact ⟨hU, hE, hNotIso, hθ, hAlign, hgW, hgK, hgB₁, hgB₂, hne⟩

/-! ### 4. Erratum 4: Constant Finite Loss on `(assumption)^c` (`statements.tex:944`) -/

/-- Counterexample to the divergence claim in `appendix/theorems/dervis/statements.tex:944`:
every `θ` satisfying `SatisfiesNotAssumption` has zero gradients and fails to recover `squarePrim`,
yet its expected squared loss equals the fixed finite positive constant
`C = ∑ i, ∑ j, (E[u_{i,j}^4] + E[E_{i,j}^2])`. Hence along the unbounded injective families
`notAssumptionKernelFamily N d M` (`2 ≤ N`) and `notAssumptionWeightFamily N d M` (`2 ≤ d`),
`expectedSqLoss` stays constant (`Tendsto ... atTop (nhds C)`), never diverging to `+∞`. -/
theorem erratum_not_assumption_loss_bounded {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} {μE : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (hE : IsZeroMeanNoise μE) (hc : 0 + d ≤ d) :
    let C : ℝ := ∑ i : Fin N, ∑ j : Fin d, ((∫ u, (u i j) ^ 4 ∂μU) + ∫ E, (E i j) ^ 2 ∂μE)
    0 < C ∧
      (∀ θ : BaseConvLayer N d, SatisfiesNotAssumption θ →
        (∀ ℓ j', expectedGradW μU μE θ squarePrim 0 hc ℓ j' = 0) ∧
        (∀ k j', expectedGradK μU μE θ squarePrim 0 hc k j' = 0) ∧
        (∀ i' j', expectedGradB₁ μU μE θ squarePrim 0 hc i' j' = 0) ∧
        (∀ i' j', expectedGradB₂ μU μE θ squarePrim 0 hc i' j' = 0) ∧
        (∃ u, bcTruncZ θ u 0 d hc ≠ squarePrim u) ∧
        expectedSqLoss μU μE θ squarePrim 0 hc = C) ∧
      (2 ≤ N → Function.Injective (notAssumptionKernelFamily N d) ∧
        (∀ M : ℝ, SatisfiesNotAssumption (notAssumptionKernelFamily N d M)) ∧
        Tendsto (fun M ↦ expectedSqLoss μU μE (notAssumptionKernelFamily N d M) squarePrim 0 hc)
          atTop (nhds C)) ∧
      (2 ≤ d → Function.Injective (notAssumptionWeightFamily N d) ∧
        (∀ M : ℝ, SatisfiesNotAssumption (notAssumptionWeightFamily N d M)) ∧
        Tendsto (fun M ↦ expectedSqLoss μU μE (notAssumptionWeightFamily N d M) squarePrim 0 hc)
          atTop (nhds C)) := by
  intro C
  have hpos : 0 < C := by
    have h0 := notAssumptionKernelFamily_satisfiesNotAssumption N d 0
    have heq := expectedSqLoss_eq_of_satisfiesNotAssumption hU hE h0 hc
    simpa [C, heq] using expectedSqLoss_pos_of_satisfiesNotAssumption hN hd hU hE h0 hc
  refine ⟨hpos, fun θ hNA ↦ ?_, fun hN2 ↦ ?_, fun hd2 ↦ ?_⟩
  · have hg := satisfiesNotAssumption_expectedGrad_eq_zero hU hE hNA hc
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2,
      bcTruncZ_ne_squarePrim_of_satisfiesNotAssumption hN hd hNA hc,
      expectedSqLoss_eq_of_satisfiesNotAssumption hU hE hNA hc⟩
  · refine ⟨notAssumptionKernelFamily_injective hN2 hd,
      notAssumptionKernelFamily_satisfiesNotAssumption N d, ?_⟩
    have hfn : (fun M : ℝ ↦
        expectedSqLoss μU μE (notAssumptionKernelFamily N d M) squarePrim 0 hc) = fun _ ↦ C :=
      funext fun M ↦ expectedSqLoss_eq_of_satisfiesNotAssumption hU hE
        (notAssumptionKernelFamily_satisfiesNotAssumption N d M) hc
    rw [hfn]; exact tendsto_const_nhds
  · refine ⟨notAssumptionWeightFamily_injective N hd2,
      notAssumptionWeightFamily_satisfiesNotAssumption N d, ?_⟩
    have hfn : (fun M : ℝ ↦
        expectedSqLoss μU μE (notAssumptionWeightFamily N d M) squarePrim 0 hc) = fun _ ↦ C :=
      funext fun M ↦ expectedSqLoss_eq_of_satisfiesNotAssumption hU hE
        (notAssumptionWeightFamily_satisfiesNotAssumption N d M) hc
    rw [hfn]; exact tendsto_const_nhds

/-- Concrete `N = 2, d = 2` instantiation of `erratum_not_assumption_loss_bounded` on
`symFourMeasure 2 2` demonstrating joint non-vacuity and convergence to a finite positive limit
along both unbounded families. -/
theorem erratum_not_assumption_loss_witness (hc : 0 + 2 ≤ 2) :
    let μ := symFourMeasure 2 2
    let C : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ((∫ u, (u i j) ^ 4 ∂μ) + ∫ E, (E i j) ^ 2 ∂μ)
    0 < C ∧
      Tendsto (fun M ↦ expectedSqLoss μ μ (notAssumptionKernelFamily 2 2 M) squarePrim 0 hc)
        atTop (nhds C) ∧
      Tendsto (fun M ↦ expectedSqLoss μ μ (notAssumptionWeightFamily 2 2 M) squarePrim 0 hc)
        atTop (nhds C) := by
  have h := erratum_not_assumption_loss_bounded (N := 2) (d := 2) (by decide) (by decide)
    (isMomentSymmetricPos_symFourMeasure 2 2) (isZeroMeanNoise_symFourMeasure 2 2) hc
  exact ⟨h.1, (h.2.2.1 (by decide)).2.2, (h.2.2.2 (by decide)).2.2⟩

end Papers.arxiv_2503_12295

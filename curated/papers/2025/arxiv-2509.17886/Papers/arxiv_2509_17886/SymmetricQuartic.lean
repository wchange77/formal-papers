module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2509_17886.QuarticFamily

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symmetric Quartic Location Model and Third-Order Score Saturation

Formalization of Section 4.1, Example `\label{ex:sat3}` (`CRB.tex:665–749`) of Sunder Ram Krishnan,
*Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`): the symmetric quartic location
density $f(x; \theta) = Z(0)^{-1} \exp(-(x - \theta)^4)$ (`\alpha = 0`), sample-observation
estimator $T(x) = x$, explicit raw scores $Y_1, Y_2, Y_3$, parity-induced orthogonality
$\langle Z_0, Y_2 \rangle_\theta = \langle Y_1, Y_2 \rangle_\theta = 0$, linear independence of the
order-$3$ score and jet tuples, stagnation $\mathcal{B}^{(2)} = \mathcal{B}^{(1)} <
\mathrm{Var}_\theta[T]$ at second order, third-order saturation $\mathcal{B}^{(3)} =
\mathrm{Var}_\theta[T]$, and exact `Real.Gamma` closed forms for $Z(0)$, $\mathrm{Var}_\theta[T]$,
and $\mathcal{B}^{(1)}$.

## Main declarations

- `Papers.arxiv_2509_17886.symQuarticDensity`, `Papers.arxiv_2509_17886.symQuarticEst`,
  `Papers.arxiv_2509_17886.isRegularStatisticalModel_symQuartic`,
  `Papers.arxiv_2509_17886.isUnbiasedRegularEstimator_symQuartic`.
- `Papers.arxiv_2509_17886.rawScore_symQuartic_one`,
  `Papers.arxiv_2509_17886.rawScore_symQuartic_two`,
  `Papers.arxiv_2509_17886.rawScore_symQuartic_three`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_symQuartic_one`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_symQuartic_two`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_symQuartic_three`.
- `Papers.arxiv_2509_17886.inner_centeredError_score_two_symQuartic`,
  `Papers.arxiv_2509_17886.inner_score_one_score_two_symQuartic`,
  `Papers.arxiv_2509_17886.linearIndependent_scoreTuple_symQuartic_three`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_symQuartic_three`.
- `Papers.arxiv_2509_17886.scoreBound_symQuartic_two_eq_one`,
  `Papers.arxiv_2509_17886.scoreBound_symQuartic_one_lt_variance`,
  `Papers.arxiv_2509_17886.scoreLp_symQuartic_three_eq_smul`,
  `Papers.arxiv_2509_17886.inner_centeredError_score_three_symQuartic`,
  `Papers.arxiv_2509_17886.centeredErrorLp_mem_scoreSubspace_symQuartic_three`,
  `Papers.arxiv_2509_17886.scoreBound_symQuartic_three_eq_variance`.
- `Papers.arxiv_2509_17886.quarticPartFun_zero_eq_gamma`,
  `Papers.arxiv_2509_17886.variance_symQuarticEst_eq_gamma`,
  `Papers.arxiv_2509_17886.scoreBound_symQuartic_one_eq_gamma`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 4.1, Example `\label{ex:sat3}` (`CRB.tex:665–749`): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter Polynomial
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

section SymmetricQuartic

/-- Density $f(x; \theta) = \exp(-(x - \theta)^4) / Z(0)$ of the symmetric quartic location model
($\alpha = 0$). -/
def symQuarticDensity (θ x : ℝ) : ℝ :=
  quarticDensity 0 θ x

/-- Definitional equation for `symQuarticDensity`. -/
theorem symQuarticDensity_def (θ : ℝ) :
    symQuarticDensity θ = fun x ↦ Real.exp (-(x - θ) ^ 4) / quarticPartFun 0 := by
  ext x; simp [symQuarticDensity]

/-- Identification of `symQuarticDensity` with `quarticDensity 0`. -/
theorem symQuarticDensity_eq_quarticDensity_zero : symQuarticDensity = quarticDensity 0 := by rfl

/-- Pointwise evaluation of `symQuarticDensity`. -/
@[simp, grind =]
theorem symQuarticDensity_apply (θ x : ℝ) :
    symQuarticDensity θ x = Real.exp (-(x - θ) ^ 4) / quarticPartFun 0 := by
  simp [symQuarticDensity]

/-- Sample-observation location estimator $T(x) = x$ for the symmetric quartic location model. -/
def symQuarticEst (x : ℝ) : ℝ := x

/-- Definitional equation `symQuarticEst = id`. -/
theorem symQuarticEst_def : symQuarticEst = id := by rfl

/-- Pointwise evaluation of `symQuarticEst`. -/
@[simp, grind =]
theorem symQuarticEst_apply (x : ℝ) : symQuarticEst x = x := by rfl

/-- At $\alpha = 0$, `quarticLocationEst 0` coincides with `symQuarticEst`. -/
theorem quarticLocationEst_zero_eq_symQuarticEst : quarticLocationEst 0 = symQuarticEst := by
  ext x; simp

/-- Regularity of the symmetric quartic location model at every order `N : ℕ` and parameter
`θ : ℝ`. -/
theorem isRegularStatisticalModel_symQuartic (N : ℕ) (θ : ℝ) :
    IsRegularStatisticalModel volume symQuarticDensity N θ :=
  isRegularStatisticalModel_quartic 0 N θ

/-- Unbiasedness and regularity of `symQuarticEst` for `symQuarticDensity` at every `θ : ℝ`. -/
theorem isUnbiasedRegularEstimator_symQuartic (θ : ℝ) :
    IsUnbiasedRegularEstimator volume symQuarticDensity θ symQuarticEst := by
  rw [symQuarticDensity_eq_quarticDensity_zero, ← quarticLocationEst_zero_eq_symQuarticEst]
  exact isUnbiasedRegularEstimator_quartic 0 θ

/-- First raw score of the symmetric quartic model: $Y_1(x; \theta) = 4 (x - \theta)^3$. -/
theorem rawScore_symQuartic_one (θ x : ℝ) :
    rawScore symQuarticDensity 1 θ x = 4 * (x - θ) ^ 3 := by
  simpa [symQuarticDensity_eq_quarticDensity_zero] using rawScore_quartic_one 0 θ x

/-- Second raw score of the symmetric quartic model: $Y_2(x; \theta) = -12 (x - \theta)^2$. -/
theorem rawScore_symQuartic_two (θ x : ℝ) :
    rawScore symQuarticDensity 2 θ x = -12 * (x - θ) ^ 2 := by
  simpa [symQuarticDensity_eq_quarticDensity_zero] using rawScore_quartic_two 0 θ x

/-- Third raw score of the symmetric quartic model: $Y_3(x; \theta) = 24 (x - \theta)$. -/
theorem rawScore_symQuartic_three (θ x : ℝ) :
    rawScore symQuarticDensity 3 θ x = 24 * (x - θ) := by
  simpa [symQuarticDensity_eq_quarticDensity_zero] using rawScore_quartic_three 0 θ x

private theorem inner_lp_eq_integral_sym {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Lp ℝ 2 μ} {f g : Ω → ℝ} (hu : (u : Ω → ℝ) =ᵐ[μ] f) (hv : (v : Ω → ℝ) =ᵐ[μ] g) :
    ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  simp [hux, hvx, mul_comm]

private theorem starProjection_eq_of_eq_sym {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U V : Submodule ℝ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (z : H) :
    U.starProjection z = V.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (h ▸ V.starProjection_apply_mem z)
    fun w hw ↦ V.starProjection_inner_eq_zero z w (h ▸ hw)

/-- Symmetry-induced orthogonality $\langle Z_0, Y_2 \rangle_\theta = 0$ in $L^2(P_\theta)$ for the
symmetric quartic location model. -/
theorem inner_centeredError_score_two_symQuartic (θ : ℝ) :
    ⟪centeredErrorLp volume symQuarticDensity symQuarticEst θ,
      scoreLp volume symQuarticDensity 2 θ⟫_ℝ = 0 := by
  have hM := isRegularStatisticalModel_symQuartic 2 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [inner_lp_eq_integral_sym (coeFn_centeredErrorLp (hT.memLp_centeredError hM))
    (coeFn_scoreLp (hM.memLp_rawScore 2 (by decide) le_rfl)), integral_densityMeasure hM]
  have hshift : (∫ x : ℝ, symQuarticDensity θ x *
        (centeredError symQuarticEst θ x * rawScore symQuarticDensity 2 θ x)) =
      ∫ u : ℝ, (Real.exp (-u ^ 4) / quarticPartFun 0) * (u * (-12 * u ^ 2)) := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun u ↦ (Real.exp (-u ^ 4) / quarticPartFun 0) * (u * (-12 * u ^ 2))) θ
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans this
    rw [rawScore_symQuartic_two, centeredError_apply, symQuarticEst_apply, symQuarticDensity_apply]
  rw [hshift]
  exact integral_odd_eq_zero fun u ↦ by ring_nf

/-- Symmetry-induced orthogonality $\langle Y_1, Y_2 \rangle_\theta = 0$ in $L^2(P_\theta)$ for the
symmetric quartic location model. -/
theorem inner_score_one_score_two_symQuartic (θ : ℝ) :
    ⟪scoreLp volume symQuarticDensity 1 θ, scoreLp volume symQuarticDensity 2 θ⟫_ℝ = 0 := by
  have hM := isRegularStatisticalModel_symQuartic 2 θ
  rw [inner_lp_eq_integral_sym (coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl (by decide)))
    (coeFn_scoreLp (hM.memLp_rawScore 2 (by decide) le_rfl)), integral_densityMeasure hM]
  have hshift : (∫ x : ℝ, symQuarticDensity θ x *
        (rawScore symQuarticDensity 1 θ x * rawScore symQuarticDensity 2 θ x)) =
      ∫ u : ℝ, (Real.exp (-u ^ 4) / quarticPartFun 0) * ((4 * u ^ 3) * (-12 * u ^ 2)) := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun u ↦ (Real.exp (-u ^ 4) / quarticPartFun 0) * ((4 * u ^ 3) * (-12 * u ^ 2))) θ
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans this
    rw [rawScore_symQuartic_one, rawScore_symQuartic_two, symQuarticDensity_apply]
  rw [hshift]
  exact integral_odd_eq_zero fun u ↦ by ring_nf

/-- Almost-everywhere formula for the first jet of `symQuarticDensity`:
$\eta_1(x; \theta) = s_\theta(x) \cdot 2 (x - \theta)^3$. -/
theorem coeFn_jetLp_symQuartic_one (θ : ℝ) :
    (jetLp volume symQuarticDensity 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity symQuarticDensity θ x * (2 * (x - θ) ^ 3) := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  filter_upwards [coeFn_jetLp_one hM (by decide)] with x hx
  rw [hx, rawScore_symQuartic_one]; ring

/-- Almost-everywhere formula for the second jet of `symQuarticDensity`:
$\eta_2(x; \theta) = s_\theta(x) (-6 (x - \theta)^2 + 4 (x - \theta)^6)$. -/
theorem coeFn_jetLp_symQuartic_two (θ : ℝ) :
    (jetLp volume symQuarticDensity 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity symQuarticDensity θ x * (-6 * (x - θ) ^ 2 + 4 * (x - θ) ^ 6) := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  filter_upwards [coeFn_jetLp_two hM (by decide)] with x hx
  rw [hx, rawScore_symQuartic_one, rawScore_symQuartic_two]; ring

/-- Almost-everywhere formula for the third jet of `symQuarticDensity`:
$\eta_3(x; \theta) = s_\theta(x) (12 (x - \theta) - 36 (x - \theta)^5 + 8 (x - \theta)^9)$. -/
theorem coeFn_jetLp_symQuartic_three (θ : ℝ) :
    (jetLp volume symQuarticDensity 3 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity symQuarticDensity θ x *
        (12 * (x - θ) - 36 * (x - θ) ^ 5 + 8 * (x - θ) ^ 9) := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  filter_upwards [coeFn_jetLp_three hM le_rfl] with x hx
  rw [hx, rawScore_symQuartic_one, rawScore_symQuartic_two, rawScore_symQuartic_three]; ring

/-- Linear independence of the first three raw scores $(Y_1, Y_2, Y_3)$ in $L^2(P_\theta)$ for the
symmetric quartic location model. -/
theorem linearIndependent_scoreTuple_symQuartic_three (θ : ℝ) :
    LinearIndependent ℝ (scoreTuple volume symQuarticDensity 3 θ) := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  rw [← LinearMap.linearIndependent_iff hM.weightIsometry.toLinearEquiv.toLinearMap
    hM.weightIsometry.toLinearEquiv.ker]
  have hcomp : (hM.weightIsometry.toLinearEquiv.toLinearMap : _ → _) ∘
        scoreTuple volume symQuarticDensity 3 θ =
      scoreImageTuple volume symQuarticDensity 3 θ := by
    ext i : 1
    simp only [Function.comp_apply, LinearEquiv.coe_coe, scoreTuple_apply, scoreImageTuple_apply]
    exact weightIsometry_scoreLp hM (Nat.succ_pos _) (by omega)
  rw [hcomp, Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [scoreImageTuple_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
    Nat.reduceAdd] at hc
  have hzero : (0 : Lp ℝ 2 volume) =
      c 0 • scoreImageLp volume symQuarticDensity 1 θ +
        c 1 • scoreImageLp volume symQuarticDensity 2 θ +
        c 2 • scoreImageLp volume symQuarticDensity 3 θ := hc.symm
  let P : ℝ[X] := C (4 * c 0) * X ^ 3 + C (-12 * c 1) * X ^ 2 + C (24 * c 2) * X
  have hae : ∀ᵐ x ∂volume, sqrtDensity (quarticDensity 0) θ x * P.eval (x - θ) = 0 := by
    have h1 := coeFn_scoreImageLp (hM.memLp_scoreImageFun (k := 1) le_rfl (by decide))
    have h2 := coeFn_scoreImageLp (hM.memLp_scoreImageFun (k := 2) (by decide) (by decide))
    have h3 := coeFn_scoreImageLp (hM.memLp_scoreImageFun (k := 3) (by decide) le_rfl)
    filter_upwards [Lp.coeFn_zero ℝ 2 volume,
      Lp.coeFn_add (c 0 • scoreImageLp volume symQuarticDensity 1 θ +
        c 1 • scoreImageLp volume symQuarticDensity 2 θ)
        (c 2 • scoreImageLp volume symQuarticDensity 3 θ),
      Lp.coeFn_add (c 0 • scoreImageLp volume symQuarticDensity 1 θ)
        (c 1 • scoreImageLp volume symQuarticDensity 2 θ),
      Lp.coeFn_smul (c 0) (scoreImageLp volume symQuarticDensity 1 θ),
      Lp.coeFn_smul (c 1) (scoreImageLp volume symQuarticDensity 2 θ),
      Lp.coeFn_smul (c 2) (scoreImageLp volume symQuarticDensity 3 θ),
      h1, h2, h3] with x hz ha12 ha1 hs0 hs1 hs2 hx1 hx2 hx3
    have hval : ((c 0 • scoreImageLp volume symQuarticDensity 1 θ +
        c 1 • scoreImageLp volume symQuarticDensity 2 θ +
        c 2 • scoreImageLp volume symQuarticDensity 3 θ : Lp ℝ 2 volume) : ℝ → ℝ) x = 0 := by
      rw [← hzero]; exact hz
    rw [ha12, Pi.add_apply, ha1, Pi.add_apply, hs0, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, hx1, hx2, hx3] at hval
    simp only [scoreImageFun_apply, smul_eq_mul] at hval
    rw [rawScore_symQuartic_one, rawScore_symQuartic_two, rawScore_symQuartic_three,
      symQuarticDensity_eq_quarticDensity_zero] at hval
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hP := polynomial_eq_zero_of_ae_mul_sqrtDensity hae
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 3) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 2) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hc2 : c 2 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- Linear independence of the first three jets $(\eta_1, \eta_2, \eta_3)$ in $L^2(\mathrm{volume})$
for the symmetric quartic location model. -/
theorem linearIndependent_jetTuple_symQuartic_three (θ : ℝ) :
    LinearIndependent ℝ (jetTuple volume symQuarticDensity 3 θ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [jetTuple_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd] at hc
  have hzero : (0 : Lp ℝ 2 volume) =
      c 0 • jetLp volume symQuarticDensity 1 θ +
        c 1 • jetLp volume symQuarticDensity 2 θ +
        c 2 • jetLp volume symQuarticDensity 3 θ := hc.symm
  let P : ℝ[X] :=
    C (2 * c 0) * X ^ 3 + C (-6 * c 1) * X ^ 2 + C (4 * c 1) * X ^ 6 +
      C (12 * c 2) * X + C (-36 * c 2) * X ^ 5 + C (8 * c 2) * X ^ 9
  have hae : ∀ᵐ x ∂volume, sqrtDensity (quarticDensity 0) θ x * P.eval (x - θ) = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 volume,
      Lp.coeFn_add (c 0 • jetLp volume symQuarticDensity 1 θ +
        c 1 • jetLp volume symQuarticDensity 2 θ)
        (c 2 • jetLp volume symQuarticDensity 3 θ),
      Lp.coeFn_add (c 0 • jetLp volume symQuarticDensity 1 θ)
        (c 1 • jetLp volume symQuarticDensity 2 θ),
      Lp.coeFn_smul (c 0) (jetLp volume symQuarticDensity 1 θ),
      Lp.coeFn_smul (c 1) (jetLp volume symQuarticDensity 2 θ),
      Lp.coeFn_smul (c 2) (jetLp volume symQuarticDensity 3 θ),
      coeFn_jetLp_symQuartic_one θ, coeFn_jetLp_symQuartic_two θ,
      coeFn_jetLp_symQuartic_three θ] with x hz ha12 ha1 hs0 hs1 hs2 hx1 hx2 hx3
    have hval : ((c 0 • jetLp volume symQuarticDensity 1 θ +
        c 1 • jetLp volume symQuarticDensity 2 θ +
        c 2 • jetLp volume symQuarticDensity 3 θ : Lp ℝ 2 volume) : ℝ → ℝ) x = 0 := by
      rw [← hzero]; exact hz
    rw [ha12, Pi.add_apply, ha1, Pi.add_apply, hs0, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, hx1, hx2, hx3] at hval
    simp only [smul_eq_mul, symQuarticDensity_eq_quarticDensity_zero] at hval
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hP := polynomial_eq_zero_of_ae_mul_sqrtDensity hae
  have hc2 : c 2 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 9) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 6) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun q : ℝ[X] ↦ q.coeff 3) hP
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_zero] at h
    norm_num at h; linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

private theorem scoreSubspace_one_eq_span_singleton {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    scoreSubspace μ f 1 θ = ℝ ∙ scoreLp μ f 1 θ := by
  rw [scoreSubspace_def]
  congr 1; ext v
  simp only [Set.mem_range, Set.mem_singleton_iff, scoreTuple_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i]; rfl, fun hv ↦ ⟨0, hv.symm⟩⟩

private theorem scoreSubspace_two_eq_sup {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    scoreSubspace μ f 2 θ = (ℝ ∙ scoreLp μ f 1 θ) ⊔ (ℝ ∙ scoreLp μ f 2 θ) := by
  rw [scoreSubspace_def, ← Submodule.span_union]
  congr 1; ext v
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, scoreTuple_apply]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- No second-order improvement in the symmetric quartic location model:
$\mathcal{B}^{(2)} = \mathcal{B}^{(1)}$ by parity orthogonality of $Y_2$ against $Y_1$ and
$Z_0$. -/
theorem scoreBound_symQuartic_two_eq_one (θ : ℝ) :
    scoreBound volume symQuarticDensity symQuarticEst 2 θ =
      scoreBound volume symQuarticDensity symQuarticEst 1 θ := by
  rw [scoreBound_def, scoreBound_def]
  have horth : (ℝ ∙ scoreLp volume symQuarticDensity 2 θ) ≤
      (ℝ ∙ scoreLp volume symQuarticDensity 1 θ)ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left, inner_score_one_score_two_symQuartic, mul_zero]
  have : ((ℝ ∙ scoreLp volume symQuarticDensity 1 θ) ⊔
      (ℝ ∙ scoreLp volume symQuarticDensity 2 θ)).HasOrthogonalProjection :=
    Submodule.instHasOrthogonalProjectionSupSpanSingleton _ _
  rw [starProjection_eq_of_eq_sym (scoreSubspace_two_eq_sup _ _ θ),
    starProjection_eq_of_eq_sym (scoreSubspace_one_eq_span_singleton _ _ θ),
    Submodule.norm_starProjection_sup_sq_of_le_orthogonal horth,
    Submodule.norm_starProjection_span_singleton_sq (scoreLp volume symQuarticDensity 2 θ),
    inner_centeredError_score_two_symQuartic]
  simp

/-- Strict Cramér--Rao gap at first order in the symmetric quartic location model:
$\mathcal{B}^{(1)} < \mathrm{Var}_\theta[T]$. -/
theorem scoreBound_symQuartic_one_lt_variance (θ : ℝ) :
    scoreBound volume symQuarticDensity symQuarticEst 1 θ <
      Var[symQuarticEst; densityMeasure volume symQuarticDensity θ] := by
  have hM := isRegularStatisticalModel_symQuartic 1 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [variance_eq_norm_centeredErrorLp_sq hM hT, scoreBound_def]
  let V := scoreSubspace volume symQuarticDensity 1 θ
  let z := centeredErrorLp volume symQuarticDensity symQuarticEst θ
  have hpy := V.norm_sq_eq_add_norm_sq_starProjection z
  rw [V.starProjection_orthogonal_val z] at hpy
  suffices hz : z ∉ V by
    have hne : z - V.starProjection z ≠ 0 := by
      intro h0
      exact hz (V.starProjection_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
    have hpos : 0 < ‖z - V.starProjection z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  intro hmem
  change z ∈ scoreSubspace volume symQuarticDensity 1 θ at hmem
  rw [scoreSubspace_one_eq_span_singleton] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have himg := congrArg hM.weightIsometry hc
  rw [map_smul, weightIsometry_scoreLp hM le_rfl le_rfl, weightIsometry_centeredErrorLp hM hT]
    at himg
  let P : ℝ[X] := C (4 * c) * X ^ 3 - X
  have hae : ∀ᵐ x ∂volume, sqrtDensity (quarticDensity 0) θ x * P.eval (x - θ) = 0 := by
    filter_upwards [Lp.coeFn_smul c (scoreImageLp volume symQuarticDensity 1 θ),
      coeFn_scoreImageLp (hM.memLp_scoreImageFun le_rfl le_rfl),
      coeFn_ambientErrorLp (hT.memLp_ambientErrorFun hM)] with x hsm hx1 hx0
    have hpt : ((c • scoreImageLp volume symQuarticDensity 1 θ : Lp ℝ 2 volume) : ℝ → ℝ) x =
        (ambientErrorLp volume symQuarticDensity symQuarticEst θ : ℝ → ℝ) x := by
      rw [himg]
    rw [hsm, Pi.smul_apply, hx1, hx0] at hpt
    simp only [scoreImageFun_apply, ambientErrorFun_apply, symQuarticEst_apply, smul_eq_mul] at hpt
    rw [rawScore_symQuartic_one, symQuarticDensity_eq_quarticDensity_zero] at hpt
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hP := congrArg (fun q : ℝ[X] ↦ q.coeff 1) (polynomial_eq_zero_of_ae_mul_sqrtDensity hae)
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_one, Polynomial.coeff_zero] at hP
  norm_num at hP

/-- Collinearity $Y_3 = 24 Z_0$ in $L^2(P_\theta)$ for the symmetric quartic location model. -/
theorem scoreLp_symQuartic_three_eq_smul (θ : ℝ) :
    scoreLp volume symQuarticDensity 3 θ =
      (24 : ℝ) • centeredErrorLp volume symQuarticDensity symQuarticEst θ := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  refine Lp.ext ?_
  filter_upwards [coeFn_scoreLp (hM.memLp_rawScore 3 (by decide) le_rfl),
    Lp.coeFn_smul (24 : ℝ) (centeredErrorLp volume symQuarticDensity symQuarticEst θ),
    coeFn_centeredErrorLp (hT.memLp_centeredError hM)] with x hx3 hsm hx0
  rw [hx3, hsm, Pi.smul_apply, hx0, rawScore_symQuartic_three, centeredError_apply,
    symQuarticEst_apply, smul_eq_mul]

/-- Exact covariance identity $\langle Z_0, Y_3 \rangle_\theta = 24 \cdot \mathrm{Var}_\theta[T]$ in
the symmetric quartic location model. -/
theorem inner_centeredError_score_three_symQuartic (θ : ℝ) :
    ⟪centeredErrorLp volume symQuarticDensity symQuarticEst θ,
      scoreLp volume symQuarticDensity 3 θ⟫_ℝ =
      24 * Var[symQuarticEst; densityMeasure volume symQuarticDensity θ] := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [scoreLp_symQuartic_three_eq_smul, inner_smul_right, real_inner_self_eq_norm_sq,
    variance_eq_norm_centeredErrorLp_sq hM hT]

/-- The centered estimation error $Z_0$ lies in the third-order score subspace
$\mathcal{T}_3^Y(\theta)$ for the symmetric quartic location model. -/
theorem centeredErrorLp_mem_scoreSubspace_symQuartic_three (θ : ℝ) :
    centeredErrorLp volume symQuarticDensity symQuarticEst θ ∈
      scoreSubspace volume symQuarticDensity 3 θ := by
  have heq : centeredErrorLp volume symQuarticDensity symQuarticEst θ =
      (1 / 24 : ℝ) • scoreTuple volume symQuarticDensity 3 θ ⟨2, by decide⟩ := by
    rw [scoreTuple_apply, show (⟨2, by decide⟩ : Fin 3).val + 1 = 3 from rfl,
      scoreLp_symQuartic_three_eq_smul, smul_smul]
    norm_num
  rw [heq, scoreSubspace_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2, by decide⟩, rfl⟩)

/-- Third-order saturation of the Bhattacharyya score bound in the symmetric quartic location model:
$\mathcal{B}^{(3)} = \mathrm{Var}_\theta[T]$. -/
theorem scoreBound_symQuartic_three_eq_variance (θ : ℝ) :
    scoreBound volume symQuarticDensity symQuarticEst 3 θ =
      Var[symQuarticEst; densityMeasure volume symQuarticDensity θ] := by
  have hM := isRegularStatisticalModel_symQuartic 3 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [scoreBound_def, variance_eq_norm_centeredErrorLp_sq hM hT,
    (scoreSubspace volume symQuarticDensity 3 θ).starProjection_eq_self_iff.mpr
      (centeredErrorLp_mem_scoreSubspace_symQuartic_three θ)]

private theorem integral_even_pow_mul_exp_neg_pow_four (k : ℕ) :
    ∫ u : ℝ, u ^ (2 * k) * Real.exp (-u ^ 4) =
      (1 / 2 : ℝ) * Real.Gamma (((2 * k : ℕ) + 1 : ℝ) / 4) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (2 * k) * Real.exp (-u ^ 4)
  have hf_int : Integrable f volume := by
    simpa [f] using integrable_pow_mul_exp_neg_quartic 0 (2 * k)
  have hf_even : ∀ u : ℝ, f (-u) = f u := by
    intro u
    simp only [f, pow_mul, neg_sq]
    have : (-u) ^ 4 = u ^ 4 := by ring
    rw [this]
  have hsplit : ∫ u : ℝ, f u = 2 * ∫ u : ℝ in Set.Ioi 0, f u := by
    have hcompl := (integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf_int).symm
    rw [Set.compl_Ioi] at hcompl
    have hic : ∫ u : ℝ in Set.Iic 0, f u = ∫ u : ℝ in Set.Ioi 0, f u := by
      calc
        ∫ u : ℝ in Set.Iic 0, f u = ∫ u : ℝ in Set.Ioi 0, f (-u) := by
          simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
        _ = ∫ u : ℝ in Set.Ioi 0, f u :=
          setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hf_even u
    rw [hcompl, hic, two_mul]
  let s : ℝ := ((2 * k : ℕ) + 1 : ℝ) / 4
  have hs_pos : 0 < s := by positivity
  have hgamma : Real.Gamma s = 4 * ∫ u : ℝ in Set.Ioi 0, f u := by
    rw [Real.Gamma_eq_integral hs_pos,
      ← integral_comp_rpow_Ioi_of_pos (g := fun y ↦ Real.exp (-y) * y ^ (s - 1))
        (by norm_num : (0 : ℝ) < 4),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have hrpow : (u ^ (4 : ℝ)) ^ (s - 1) = u ^ ((2 * k : ℕ) - 3 : ℝ) := by
      rw [← Real.rpow_mul hu_pos.le]
      congr 1
      simp only [s]; ring
    have hmul : u ^ ((4 : ℝ) - 1) * (u ^ (4 : ℝ)) ^ (s - 1) = u ^ (2 * k) := by
      rw [hrpow, ← Real.rpow_add hu_pos]
      have hexp : (4 : ℝ) - 1 + ((2 * k : ℕ) - 3 : ℝ) = ((2 * k : ℕ) : ℝ) := by ring
      rw [hexp, Real.rpow_natCast]
    have hu4 : u ^ (4 : ℝ) = u ^ 4 := by norm_cast
    simp only [f, smul_eq_mul]
    calc
      (4 * u ^ ((4 : ℝ) - 1)) * (Real.exp (-(u ^ (4 : ℝ))) * (u ^ (4 : ℝ)) ^ (s - 1))
        = 4 * ((u ^ ((4 : ℝ) - 1) * (u ^ (4 : ℝ)) ^ (s - 1)) *
            Real.exp (-(u ^ (4 : ℝ)))) := by ring
      _ = 4 * (u ^ (2 * k) * Real.exp (-u ^ 4)) := by rw [hmul, hu4]
  change ∫ u : ℝ, f u = (1 / 2 : ℝ) * Real.Gamma s
  linarith

/-- Closed-form Gamma evaluation of the symmetric quartic partition function:
$Z(0) = \frac{1}{2} \Gamma(1/4)$. -/
theorem quarticPartFun_zero_eq_gamma :
    quarticPartFun 0 = (1 / 2 : ℝ) * Real.Gamma (1 / 4) := by
  have h := integral_even_pow_mul_exp_neg_pow_four 0
  simpa [quarticPartFun_def] using h

/-- Closed-form Gamma evaluation of the variance of `symQuarticEst`:
$\mathrm{Var}_\theta[T] = \Gamma(3/4) / \Gamma(1/4)$. -/
theorem variance_symQuarticEst_eq_gamma (θ : ℝ) :
    Var[symQuarticEst; densityMeasure volume symQuarticDensity θ] =
      Real.Gamma (3 / 4) / Real.Gamma (1 / 4) := by
  have hM := isRegularStatisticalModel_symQuartic 1 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [variance_eq_norm_centeredErrorLp_sq hM hT, ← real_inner_self_eq_norm_sq,
    inner_lp_eq_integral_sym (coeFn_centeredErrorLp (hT.memLp_centeredError hM))
      (coeFn_centeredErrorLp (hT.memLp_centeredError hM)),
    integral_densityMeasure hM]
  have hshift : (∫ x : ℝ, symQuarticDensity θ x *
        (centeredError symQuarticEst θ x * centeredError symQuarticEst θ x)) =
      (∫ u : ℝ, u ^ (2 * 1) * Real.exp (-u ^ 4)) / quarticPartFun 0 := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun u ↦ u ^ (2 * 1) * Real.exp (-u ^ 4) / quarticPartFun 0) θ
    rw [← integral_div]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans this
    simp only [symQuarticDensity_apply, centeredError_apply, symQuarticEst_apply]; ring
  rw [hshift, integral_even_pow_mul_exp_neg_pow_four 1, quarticPartFun_zero_eq_gamma]
  have hpos : (0 : ℝ) < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h34 : ((2 * 1 : ℕ) + 1 : ℝ) / 4 = 3 / 4 := by norm_num
  rw [h34]
  field_simp [hpos.ne']

/-- Closed-form Gamma evaluation of the first-order Cramér--Rao bound in the symmetric quartic
location model: $\mathcal{B}^{(1)} = \Gamma(1/4) / (16 \Gamma(7/4))$. -/
theorem scoreBound_symQuartic_one_eq_gamma (θ : ℝ) :
    scoreBound volume symQuarticDensity symQuarticEst 1 θ =
      Real.Gamma (1 / 4) / (16 * Real.Gamma (7 / 4)) := by
  have hM := isRegularStatisticalModel_symQuartic 1 θ
  have hT := isUnbiasedRegularEstimator_symQuartic θ
  rw [scoreBound_def, starProjection_eq_of_eq_sym (scoreSubspace_one_eq_span_singleton _ _ θ),
    Submodule.norm_starProjection_span_singleton_sq]
  have hnum : ⟪centeredErrorLp volume symQuarticDensity symQuarticEst θ,
      scoreLp volume symQuarticDensity 1 θ⟫_ℝ = 1 := by
    rw [inner_lp_eq_integral_sym (coeFn_centeredErrorLp (hT.memLp_centeredError hM))
      (coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl le_rfl))]
    exact integral_centeredError_mul_rawScore_one hM le_rfl hT
  have hden : ‖scoreLp volume symQuarticDensity 1 θ‖ ^ 2 =
      16 * Real.Gamma (7 / 4) / Real.Gamma (1 / 4) := by
    rw [← real_inner_self_eq_norm_sq,
      inner_lp_eq_integral_sym (coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl le_rfl))
        (coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl le_rfl)),
      integral_densityMeasure hM]
    have hshift : (∫ x : ℝ, symQuarticDensity θ x *
          (rawScore symQuarticDensity 1 θ x * rawScore symQuarticDensity 1 θ x)) =
        16 * (∫ u : ℝ, u ^ (2 * 3) * Real.exp (-u ^ 4)) / quarticPartFun 0 := by
      have := integral_sub_right_eq_self (μ := volume)
        (fun u ↦ 16 * (u ^ (2 * 3) * Real.exp (-u ^ 4)) / quarticPartFun 0) θ
      rw [← integral_const_mul, ← integral_div]
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans this
      simp only [symQuarticDensity_apply, rawScore_symQuartic_one]; ring
    rw [hshift, integral_even_pow_mul_exp_neg_pow_four 3, quarticPartFun_zero_eq_gamma]
    have hpos : (0 : ℝ) < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hnum_eq : ((2 * 3 : ℕ) + 1 : ℝ) / 4 = 7 / 4 := by norm_num
    rw [hnum_eq]
    field_simp [hpos.ne']
  rw [hnum, hden]
  have h1 : (0 : ℝ) < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h7 : (0 : ℝ) < Real.Gamma (7 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  field_simp [h1.ne', h7.ne']

end SymmetricQuartic

end Papers.arxiv_2509_17886

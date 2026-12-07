module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2104_14012.FilterRecurrences

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Full-Matrix Kalman Filter Derivation for Online Skill Rating

Formalizes Section III-B (``) of Szczecinski and Tihon (`arXiv:2104.14012v1`) on
`EuclideanSpace ℝ ι` and `Matrix ι ι ℝ`: Chapman–Kolmogorov prediction, posterior objective
`kfObjectiveQ`, Taylor surrogate `ellTilde` / `kfQuadraticQ`, Sherman–Morrison covariance
`kfCovUpdate`, unique maximizer `kfLinearizedMode`, one-shot `kfStep`, and recursive `PosDef`.

## Main declarations

* `Papers.arxiv_2104_14012.posDef_kfPredCov_of_eps_pos`,
  `Papers.arxiv_2104_14012.integral_skillTransitionPDFReal_mul_multivariateGaussianPDFReal`.
* `Papers.arxiv_2104_14012.kfObjectiveQ`,
  `Papers.arxiv_2104_14012.isMaxOn_posterior_iff_isMaxOn_kfObjectiveQ`,
  `Papers.arxiv_2104_14012.hasFDerivAt_kfObjectiveQ`,
  `Papers.arxiv_2104_14012.hasFDerivAt_kfObjectiveQGrad`.
* `Papers.arxiv_2104_14012.ellTilde`, `Papers.arxiv_2104_14012.kfQuadraticQ`,
  `Papers.arxiv_2104_14012.kfQuadraticQGrad`,
  `Papers.arxiv_2104_14012.hasFDerivAt_kfQuadraticQ`.
* `Papers.arxiv_2104_14012.inv_add_vecMulVec_eq_kfCovUpdate`,
  `Papers.arxiv_2104_14012.kfLinearizedMode`,
  `Papers.arxiv_2104_14012.isMaxOn_kfQuadraticQ_iff`,
  `Papers.arxiv_2104_14012.posDef_kfCov`.

## Source correspondence

* ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, `` in
  `main.arxiv.tex` (`arXiv:2104.14012v1`).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2104_14012

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped InnerProductSpace ENNReal

/-! ### 1. Chapman–Kolmogorov Gaussian Predictive Step -/

section PredictiveStep
variable {ι : Type*} [DecidableEq ι]

/-- Positive-semidefiniteness of `kfPredCov β_t ε_t V` when `V.PosSemidef` and `0 ≤ ε_t`. -/
theorem posSemidef_kfPredCov {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (β_t : ℝ) {ε_t : ℝ}
    (hε : 0 ≤ ε_t) : (kfPredCov β_t ε_t V).PosSemidef :=
  kfPredCov_def β_t ε_t V ▸ (hV.smul (sq_nonneg β_t)).add (Matrix.PosDef.one.posSemidef.smul hε)

/-- Positive-definiteness of `kfPredCov β_t ε_t V` when `V.PosSemidef` and `0 < ε_t`. -/
theorem posDef_kfPredCov_of_eps_pos {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (β_t : ℝ) {ε_t : ℝ}
    (hε : 0 < ε_t) : (kfPredCov β_t ε_t V).PosDef := by
  rw [kfPredCov_def, add_comm]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef (hV.smul (sq_nonneg β_t))

/-- Positive-definiteness of `kfPredCov β_t ε_t V` when `V.PosDef`, `β_t ≠ 0`, and `0 ≤ ε_t`. -/
theorem posDef_kfPredCov_of_beta_ne_zero {V : Matrix ι ι ℝ} (hV : V.PosDef) {β_t : ℝ}
    (hβ : β_t ≠ 0) {ε_t : ℝ} (hε : 0 ≤ ε_t) : (kfPredCov β_t ε_t V).PosDef :=
  kfPredCov_def β_t ε_t V ▸
    (hV.smul (sq_pos_of_ne_zero hβ)).add_posSemidef (Matrix.PosDef.one.posSemidef.smul hε)

private lemma posDef_kfPredCov_of_or {β_t ε_t : ℝ} (hβε : (β_t ≠ 0 ∧ 0 ≤ ε_t) ∨ 0 < ε_t)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : (kfPredCov β_t ε_t V).PosDef :=
  hβε.elim (fun ⟨hβ, hε⟩ ↦ posDef_kfPredCov_of_beta_ne_zero hV hβ hε)
    (posDef_kfPredCov_of_eps_pos hV.posSemidef β_t)

variable [Fintype ι]

/-- Measure-level Chapman–Kolmogorov identity for damped Gaussian transition and drift. -/
theorem map_smul_conv_multivariateGaussian (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) (β_t : ℝ) {ε_t : ℝ} (hε : 0 ≤ ε_t) :
    ((multivariateGaussian μ V).map (fun θ ↦ β_t • θ)) ∗
        multivariateGaussian 0 (ε_t • (1 : Matrix ι ι ℝ)) =
      multivariateGaussian (β_t • μ) (kfPredCov β_t ε_t V) := by
  rw [show (multivariateGaussian μ V).map (fun θ ↦ β_t • θ) =
      multivariateGaussian (β_t • μ) (β_t ^ 2 • V) by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian μ hV 0 β_t,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian (β_t • μ) 0
      (hV.smul (sq_nonneg β_t)) (Matrix.PosDef.one.posSemidef.smul hε), add_zero, kfPredCov_def]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) : ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hA.eq]

private lemma integral_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have huniv : multivariateGaussian m S Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable]
  simp_rw [← congr_fun (TauCeti.Probability.multivariateGaussianPDF_def m S) _]; rw [huniv]; simp

/-- Lebesgue density Chapman–Kolmogorov integral yielding `N(θ; β_t μ, kfPredCov β_t ε_t V)`. -/
theorem integral_skillTransitionPDFReal_mul_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (β_t : ℝ) {ε_t : ℝ} (hε : 0 < ε_t) (θ : EuclideanSpace ℝ ι) :
    ∫ θ_prev, skillTransitionPDFReal β_t ε_t θ_prev θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ V θ_prev =
      TauCeti.Probability.multivariateGaussianPDFReal (β_t • μ) (kfPredCov β_t ε_t V) θ := by
  set E : Matrix ι ι ℝ := ε_t • 1 with hE_def; have hE : E.PosDef := Matrix.PosDef.one.smul hε
  set Vbar : Matrix ι ι ℝ := kfPredCov β_t ε_t V with hVbar_def
  let U : Matrix ι ι ℝ := β_t • 1; have hU_conj : Uᴴ = U := by simp [U]
  set P : Matrix ι ι ℝ := V⁻¹ + U * E⁻¹ * Uᴴ with hP_def
  have hP_eq : P = V⁻¹ + β_t ^ 2 • E⁻¹ := by simp [hP_def, U, smul_smul, sq]
  have hP : P.PosDef := hP_eq ▸ hV.inv.add_posSemidef (hE.inv.posSemidef.smul (sq_nonneg β_t))
  have hVbar_eq : E + Uᴴ * V * U = Vbar := by
    simp [hE_def, U, hVbar_def, kfPredCov_def, smul_smul, sq, add_comm]
  have hWoodbury : Vbar⁻¹ = E⁻¹ - β_t ^ 2 • (E⁻¹ * P⁻¹ * E⁻¹) := by
    have hW := hE.woodbury_inv_eq_sub hV U
    rw [hVbar_eq] at hW; simpa [hP_def, U, smul_smul, sq, Matrix.mul_assoc] using hW
  let _ := hV.isUnit.invertible; let _ := hE.isUnit.invertible; let _ := hP.isUnit.invertible
  have hrpow : E.det ^ (-(1 : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2) =
      Vbar.det ^ (-(1 : ℝ) / 2) * (P⁻¹).det ^ (-(1 : ℝ) / 2) := by
    have hVbar : Vbar.PosDef := posDef_kfPredCov_of_eps_pos hV.posSemidef β_t hε
    have hdetP := Matrix.det_add_mul_mul_eq_mul_det U U hV.inv.isUnit hE.inv.isUnit
    rw [show V⁻¹ + U * E⁻¹ * U = P by rw [hP_def, hU_conj], show (E⁻¹)⁻¹ + U * (V⁻¹)⁻¹ * U = Vbar by
      rw [inv_inv_of_invertible E, inv_inv_of_invertible V, ← hVbar_eq, hU_conj]] at hdetP
    have := hE.det_pos.ne'; have := hV.det_pos.ne'; have := hVbar.det_pos.ne'
    have hdet_rel : E.det * V.det = Vbar.det * (P⁻¹).det := by
      simp only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdetP ⊢; rw [hdetP]; field_simp
    rw [← Real.mul_rpow hE.det_pos.le hV.det_pos.le,
      ← Real.mul_rpow hVbar.det_pos.le hP.inv.det_pos.le, hdet_rel]
  set r := θ - β_t • μ with hr_def
  let δ₀ := P⁻¹.toEuclideanLin (β_t • E⁻¹.toEuclideanLin r); let m_post := μ + δ₀
  have hquad (θ_prev : EuclideanSpace ℝ ι) :
      ⟪θ - β_t • θ_prev, E⁻¹.toEuclideanLin (θ - β_t • θ_prev)⟫_ℝ +
        ⟪θ_prev - μ, V⁻¹.toEuclideanLin (θ_prev - μ)⟫_ℝ = ⟪r, Vbar⁻¹.toEuclideanLin r⟫_ℝ +
        ⟪θ_prev - m_post, (P⁻¹)⁻¹.toEuclideanLin (θ_prev - m_post)⟫_ℝ := by
    set δ := θ_prev - μ with hδ_def
    have hPδ₀ : P.toEuclideanLin δ₀ = β_t • E⁻¹.toEuclideanLin r := by
      simp only [δ₀, ← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hP.det_pos.ne' _
    have hδ₀_quad : ⟪δ₀, P.toEuclideanLin δ₀⟫_ℝ =
        β_t ^ 2 * ⟪r, (E⁻¹ * P⁻¹ * E⁻¹).toEuclideanLin r⟫_ℝ := by
      rw [hPδ₀]; simp only [δ₀, map_smul, real_inner_smul_left, real_inner_smul_right]
      have hquadE := Matrix.inner_toEuclideanLin_toEuclideanLin E⁻¹ P⁻¹ r
      rw [hE.inv.isHermitian.eq] at hquadE; rw [real_inner_comm (E⁻¹.toEuclideanLin r) _, hquadE]
      ring
    have hPδ : ⟪δ, P.toEuclideanLin δ⟫_ℝ =
        ⟪δ, V⁻¹.toEuclideanLin δ⟫_ℝ + β_t ^ 2 * ⟪δ, E⁻¹.toEuclideanLin δ⟫_ℝ := by
      simp [hP_eq, map_add, map_smul, inner_add_right, real_inner_smul_right]
    have hVr : ⟪r, Vbar⁻¹.toEuclideanLin r⟫_ℝ =
        ⟪r, E⁻¹.toEuclideanLin r⟫_ℝ - β_t ^ 2 * ⟪r, (E⁻¹ * P⁻¹ * E⁻¹).toEuclideanLin r⟫_ℝ := by
      simp [hWoodbury, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    rw [show θ - β_t • θ_prev = r - β_t • δ by simp only [hr_def, hδ_def, smul_sub]; abel,
      show θ_prev - m_post = δ - δ₀ by simp only [m_post, hδ_def]; abel, inv_inv_of_invertible P,
      hVr]; simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (P.toEuclideanLin δ) δ₀, inner_toEuclideanLin_symm hP.isHermitian δ δ₀,
      hδ₀_quad, hPδ₀, real_inner_smul_right, hPδ, real_inner_comm (E⁻¹.toEuclideanLin r) δ,
      inner_toEuclideanLin_symm hE.inv.isHermitian r δ]; ring
  have hpt (θ_prev : EuclideanSpace ℝ ι) : skillTransitionPDFReal β_t ε_t θ_prev θ *
        TauCeti.Probability.multivariateGaussianPDFReal μ V θ_prev =
      TauCeti.Probability.multivariateGaussianPDFReal (β_t • μ) Vbar θ *
        TauCeti.Probability.multivariateGaussianPDFReal m_post P⁻¹ θ_prev := by
    rw [skillTransitionPDFReal_def, ← hE_def,
      congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def (β_t • θ_prev) E) θ,
      congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def μ V) θ_prev,
      congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def (β_t • μ) Vbar) θ,
      congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def m_post P⁻¹) θ_prev, ← hr_def]
    have hexp : exp (-⟪θ - β_t • θ_prev, E⁻¹.toEuclideanLin (θ - β_t • θ_prev)⟫_ℝ / 2) *
        exp (-⟪θ_prev - μ, V⁻¹.toEuclideanLin (θ_prev - μ)⟫_ℝ / 2) =
      exp (-⟪r, Vbar⁻¹.toEuclideanLin r⟫_ℝ / 2) *
        exp (-⟪θ_prev - m_post, (P⁻¹)⁻¹.toEuclideanLin (θ_prev - m_post)⟫_ℝ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad θ_prev]
    set c := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
    linear_combination c * c * (E.det ^ (-(1 : ℝ) / 2) * V.det ^ (-(1 : ℝ) / 2)) * hexp +
      c * c * (exp (-⟪r, Vbar⁻¹.toEuclideanLin r⟫_ℝ / 2) *
        exp (-⟪θ_prev - m_post, (P⁻¹)⁻¹.toEuclideanLin (θ_prev - m_post)⟫_ℝ / 2)) * hrpow
  simp_rw [hpt, integral_const_mul, integral_multivariateGaussianPDFReal m_post hP.inv, mul_one]

end PredictiveStep

/-! ### 2. Unnormalized Posterior Density and Log-Posterior Objective `Q(θ)` -/

section PosteriorObjective
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-posterior objective `Q(θ)` in the Kalman Filter rating. -/
noncomputable def kfObjectiveQ (ell : ℝ → Y → ℝ) (s β_t : ℝ) (x μ_prev : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (y : Y) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ell (skillDiff x θ / s) y - 2⁻¹ * ⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ
@[simp] lemma kfObjectiveQ_apply (ell : ℝ → Y → ℝ) (s β_t : ℝ) (x μ_prev : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (y : Y) (θ : EuclideanSpace ℝ ι) :
    kfObjectiveQ ell s β_t x μ_prev Vbar y θ = ell (skillDiff x θ / s) y -
      2⁻¹ * ⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ := by rfl

/-- Exact proportionality of `P(y_t | θ) N(θ; β_t μ_{t-1}, V̄_t)` to `exp(kfObjectiveQ)`. -/
theorem outcomeLikelihood_mul_multivariateGaussianPDFReal {L : ℝ → Y → ℝ} {s : ℝ} (β_t : ℝ)
    {x : EuclideanSpace ℝ ι} (μ_prev : EuclideanSpace ℝ ι) (Vbar : Matrix ι ι ℝ) {y : Y}
    {θ : EuclideanSpace ℝ ι} (hL : 0 < L (skillDiff x θ / s) y) : outcomeLikelihood L s x θ y *
        TauCeti.Probability.multivariateGaussianPDFReal (β_t • μ_prev) Vbar θ =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Vbar.det ^ (-(1 : ℝ) / 2) *
        Real.exp (kfObjectiveQ (outcomeLogLikelihood L) s β_t x μ_prev Vbar y θ) := by
  rw [outcomeLikelihood_def,
    congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def (β_t • μ_prev) Vbar) θ,
    kfObjectiveQ_apply, outcomeLogLikelihood_def, Real.exp_sub, Real.exp_log hL,
    div_eq_mul_inv (L _ y), ← Real.exp_neg,
    show -(2⁻¹ * ⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ) =
      -⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ / 2 by ring]; ring

/-- Mode equivalence between the unnormalized posterior density and `kfObjectiveQ`. -/
theorem isMaxOn_posterior_iff_isMaxOn_kfObjectiveQ {L : ℝ → Y → ℝ} {s : ℝ} (β_t : ℝ)
    {x : EuclideanSpace ℝ ι} (μ_prev : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ}
    (hVbar : Vbar.PosDef) {y : Y} (hL : ∀ θ, 0 < L (skillDiff x θ / s) y)
    (θ_star : EuclideanSpace ℝ ι) : IsMaxOn (fun θ ↦ outcomeLikelihood L s x θ y *
        TauCeti.Probability.multivariateGaussianPDFReal (β_t • μ_prev) Vbar θ) Set.univ θ_star ↔
      IsMaxOn (kfObjectiveQ (outcomeLogLikelihood L) s β_t x μ_prev Vbar y) Set.univ θ_star := by
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Vbar.det ^ (-(1 : ℝ) / 2) := by
    have := hVbar.det_pos; positivity
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine forall_congr' fun θ ↦ by
    rw [outcomeLikelihood_mul_multivariateGaussianPDFReal β_t μ_prev Vbar (hL θ),
      outcomeLikelihood_mul_multivariateGaussianPDFReal β_t μ_prev Vbar (hL θ_star),
      mul_le_mul_iff_right₀ hc, Real.exp_le_exp]

end PosteriorObjective

/-! ### 3. Gradient, Hessian, and Quadratic Taylor Surrogate -/

section TaylorSurrogate
variable {ι Y : Type*}

/-- Concavity of `z ↦ ell z y` implies `0 ≤ h₀` for `-ell''(z₀; y)`. -/
theorem neg_second_deriv_nonneg_of_concaveOn {ell g : ℝ → Y → ℝ} {y : Y} {z₀ h₀ : ℝ}
    (hell : ConcaveOn ℝ Set.univ (fun z ↦ ell z y))
    (hg : ∀ z, HasDerivAt (fun w ↦ ell w y) (g z y) z) (hh : HasDerivAt (fun z ↦ g z y) (-h₀) z₀) :
    0 ≤ h₀ := by
  have hant := hell.antitoneOn_deriv (fun z _ ↦ (hg z).differentiableAt)
  rw [show deriv (fun w ↦ ell w y) = fun z ↦ g z y from funext fun z ↦ (hg z).deriv] at hant
  linarith [hh.nonpos_of_antitone (fun a b hab ↦ hant trivial trivial hab)]

/-- Fréchet derivative `(s⁻¹ * g₀) • innerSL ℝ x` of `θ ↦ ell(x_tᵀ θ / s; y_t)` at `θ₀`. -/
theorem hasFDerivAt_outcomeLogLikelihood_term [Fintype ι] {ell : ℝ → Y → ℝ} {s g₀ : ℝ}
    {x θ₀ : EuclideanSpace ℝ ι} {y : Y}
    (hg : HasDerivAt (fun z ↦ ell z y) g₀ (skillDiff x θ₀ / s)) :
    HasFDerivAt (fun θ ↦ ell (skillDiff x θ / s) y) ((s⁻¹ * g₀) • innerSL ℝ x) θ₀ := by
  have hlin : HasFDerivAt (fun θ ↦ skillDiff x θ / s) (s⁻¹ • innerSL ℝ x) θ₀ :=
    (show (fun θ ↦ skillDiff x θ / s) = s⁻¹ • innerSL ℝ x by
      ext θ; simp [skillDiff_def, div_eq_inv_mul]) ▸ (s⁻¹ • innerSL ℝ x).hasFDerivAt
  refine (hg.comp_hasFDerivAt θ₀ hlin).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

variable [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_vecMulVec_apply (x v : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin v = ⟪x, v⟫_ℝ • x := by
  apply WithLp.ofLp_injective 2; ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc, mul_comm]

private lemma hasFDerivAt_scaled_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ)
    (m θ : EuclideanSpace ℝ ι) : HasFDerivAt (fun u ↦ c * ⟪u - m, A.toEuclideanLin (u - m)⟫_ℝ)
      ((2 * c) • innerSL ℝ (A.toEuclideanLin (θ - m))) θ := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) θ).sub_const m
  have hlin : HasFDerivAt (fun u ↦ A.toEuclideanLin (u - m)) (Matrix.toEuclideanCLM (𝕜 := ℝ) A) θ :=
    by simpa [Function.comp_def, Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp θ hsub
  refine ((hsub.inner ℝ hlin).const_mul c).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
    innerSL_apply_apply, smul_eq_mul, id_eq]
  rw [← inner_toEuclideanLin_symm hA (θ - m) v, real_inner_comm (A.toEuclideanLin (θ - m)) v]; ring

/-- Fréchet derivative `-(h₀ / s²) • (x_t ⊗ x_tᵀ)` of `θ ↦ (s⁻¹ * g(x_tᵀ θ / s; y_t)) • x_t`. -/
theorem hasFDerivAt_outcomeLogLikelihood_grad {g : ℝ → Y → ℝ} {s h₀ : ℝ}
    {x θ₀ : EuclideanSpace ℝ ι} {y : Y}
    (hh : HasDerivAt (fun z ↦ g z y) (-h₀) (skillDiff x θ₀ / s)) :
    HasFDerivAt (fun θ ↦ (s⁻¹ * g (skillDiff x θ / s) y) • x)
      (-(h₀ / s ^ 2) • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec x.ofLp x.ofLp)) θ₀ := by
  refine (((hasFDerivAt_outcomeLogLikelihood_term hh).const_mul s⁻¹).smul_const x).congr_fderiv ?_
  ext v i; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    Matrix.toEuclideanCLM_apply, toEuclideanLin_vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    div_eq_inv_mul]; ring

/-- Fréchet derivative of the exact posterior log-objective `kfObjectiveQ` for symmetric `Vbar`. -/
theorem hasFDerivAt_kfObjectiveQ {ell : ℝ → Y → ℝ} {s β_t g₀ : ℝ}
    {x μ_prev θ₀ : EuclideanSpace ℝ ι} {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.IsHermitian) {y : Y}
    (hg : HasDerivAt (fun z ↦ ell z y) g₀ (skillDiff x θ₀ / s)) :
    HasFDerivAt (kfObjectiveQ ell s β_t x μ_prev Vbar y)
      (innerSL ℝ ((s⁻¹ * g₀) • x - Vbar⁻¹.toEuclideanLin (θ₀ - β_t • μ_prev))) θ₀ := by
  have htot := (hasFDerivAt_outcomeLogLikelihood_term hg).sub
    (hasFDerivAt_scaled_quad hVbar.inv 2⁻¹ (β_t • μ_prev) θ₀)
  refine (htot.congr_of_eventuallyEq (.of_forall fun _ ↦ by rfl)).congr_fderiv ?_
  ext v; simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
    real_inner_smul_left, smul_eq_mul]; ring

/-- Fréchet derivative of the gradient vector field of `kfObjectiveQ`, equal to the negated
precision operator `-((h₀ / s²) • x xᵀ + Vbar⁻¹)`. -/
theorem hasFDerivAt_kfObjectiveQGrad {g : ℝ → Y → ℝ} {s β_t h₀ : ℝ}
    {x μ_prev θ₀ : EuclideanSpace ℝ ι} (Vbar : Matrix ι ι ℝ) {y : Y}
    (hh : HasDerivAt (fun z ↦ g z y) (-h₀) (skillDiff x θ₀ / s)) :
    HasFDerivAt
      (fun θ ↦ (s⁻¹ * g (skillDiff x θ / s) y) • x - Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev))
      (-Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹)) θ₀ := by
  have hlin := (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹).hasFDerivAt.comp θ₀
    ((hasFDerivAt_id (𝕜 := ℝ) θ₀).sub_const (β_t • μ_prev))
  refine ((hasFDerivAt_outcomeLogLikelihood_grad hh).sub hlin).congr_fderiv ?_
  ext v; simp only [sub_apply, neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, neg_smul]; abel

/-- Second-order Taylor approximation `ℓ̃(θ)` of `θ ↦ ℓ(x_tᵀ θ / s; y_t)` around `θ₀`. -/
noncomputable def ellTilde (s ell₀ g₀ h₀ : ℝ) (x θ₀ θ : EuclideanSpace ℝ ι) : ℝ :=
  ell₀ + ⟪(s⁻¹ * g₀) • x, θ - θ₀⟫_ℝ -
    2⁻¹ * (h₀ / s ^ 2) * ⟪θ - θ₀, (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - θ₀)⟫_ℝ
lemma ellTilde_def (s ell₀ g₀ h₀ : ℝ) (x θ₀ θ : EuclideanSpace ℝ ι) :
    ellTilde s ell₀ g₀ h₀ x θ₀ θ = ell₀ + ⟪(s⁻¹ * g₀) • x, θ - θ₀⟫_ℝ - 2⁻¹ * (h₀ / s ^ 2) *
      ⟪θ - θ₀, (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - θ₀)⟫_ℝ := by rfl

/-- Scalar-projection form of `ellTilde` in terms of `skillDiff x (θ - θ₀)`. -/
theorem ellTilde_eq_scalar (s ell₀ g₀ h₀ : ℝ) (x θ₀ θ : EuclideanSpace ℝ ι) :
    ellTilde s ell₀ g₀ h₀ x θ₀ θ = ell₀ + (g₀ / s) * skillDiff x (θ - θ₀) -
      2⁻¹ * (h₀ / s ^ 2) * skillDiff x (θ - θ₀) ^ 2 := by
  rw [ellTilde_def, toEuclideanLin_vecMulVec_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x (θ - θ₀), skillDiff_def, div_eq_inv_mul]; ring

/-- Quadratic surrogate objective `Q̃(θ)` replacing `ℓ` with `ellTilde` in `kfObjectiveQ`. -/
noncomputable def kfQuadraticQ (s β_t ell₀ g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ellTilde s ell₀ g₀ h₀ x θ₀ θ -
    2⁻¹ * ⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ
@[simp] lemma kfQuadraticQ_apply (s β_t ell₀ g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar θ = ellTilde s ell₀ g₀ h₀ x θ₀ θ -
      2⁻¹ * ⟪θ - β_t • μ_prev, Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)⟫_ℝ := by rfl

/-- Euclidean gradient vector of `kfQuadraticQ`. -/
noncomputable def kfQuadraticQGrad (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (g₀ / s) • x - (h₀ / s ^ 2) • (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - θ₀) -
    Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev)
lemma kfQuadraticQGrad_def (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ =
      (g₀ / s) • x - (h₀ / s ^ 2) • (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin (θ - θ₀) -
        Vbar⁻¹.toEuclideanLin (θ - β_t • μ_prev) := by rfl

private lemma kfQuadraticQGrad_eq_sub (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ =
      ((g₀ / s + (h₀ / s ^ 2) * skillDiff x θ₀) • x + Vbar⁻¹.toEuclideanLin (β_t • μ_prev)) -
        ((h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹).toEuclideanLin θ := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [kfQuadraticQGrad_def, skillDiff_def, map_add, map_smul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, toEuclideanLin_vecMulVec_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Fréchet derivative of `kfQuadraticQ` for symmetric `Vbar`. -/
theorem hasFDerivAt_kfQuadraticQ (s β_t ell₀ g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.IsHermitian) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar)
      (innerSL ℝ (kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ)) θ := by
  have hxx : (Matrix.vecMulVec x.ofLp x.ofLp).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hlin := ((hasFDerivAt_const ((s⁻¹ * g₀) • x) θ).inner ℝ
    ((hasFDerivAt_id (𝕜 := ℝ) θ).sub_const θ₀)).const_add ell₀
  have htot := (hlin.sub (hasFDerivAt_scaled_quad hxx (2⁻¹ * (h₀ / s ^ 2)) θ₀ θ)).sub
    (hasFDerivAt_scaled_quad hVbar.inv 2⁻¹ (β_t • μ_prev) θ)
  refine (htot.congr_of_eventuallyEq (.of_forall fun _ ↦ by rfl)).congr_fderiv ?_
  ext v; simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, kfQuadraticQGrad_def, inner_zero_left, inner_sub_left,
    real_inner_smul_left, smul_eq_mul, div_eq_inv_mul, id_eq]; ring

/-- Fréchet derivative of `kfQuadraticQGrad`, equal to the negated precision operator. -/
theorem hasFDerivAt_kfQuadraticQGrad (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar) (-Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹)) θ := by
  let P := (h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹
  let b := (g₀ / s + (h₀ / s ^ 2) * skillDiff x θ₀) • x + Vbar⁻¹.toEuclideanLin (β_t • μ_prev)
  rw [show kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar =
      fun u ↦ b - Matrix.toEuclideanCLM (𝕜 := ℝ) P u from funext fun u ↦ by
    dsimp only [b, P]; rw [kfQuadraticQGrad_eq_sub, Matrix.toEuclideanCLM_apply]]
  exact ((hasFDerivAt_const b θ).sub (Matrix.toEuclideanCLM (𝕜 := ℝ) P).hasFDerivAt).congr_fderiv
    (zero_sub _)

end TaylorSurrogate

/-! ### 4. Sherman–Morrison Covariance, Newton Step, One-Shot `KF`, and Recursive `PosDef` -/

section KalmanUpdate
variable {ι Y : Type*} [Fintype ι]

/-- Nonnegativity of `ω_t = kfPredVar Vbar x` for `Vbar.PosSemidef`. -/
theorem kfPredVar_nonneg {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ kfPredVar Vbar x := by
  rw [kfPredVar_def]; simpa [star_trivial] using hVbar.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `s² + h₀ * kfPredVar Vbar x` when `s ≠ 0`, `0 ≤ h₀`, `Vbar.PosSemidef`. -/
theorem kfDenom_pos {s : ℝ} (hs : s ≠ 0) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {Vbar : Matrix ι ι ℝ}
    (hVbar : Vbar.PosSemidef) (x : EuclideanSpace ℝ ι) : 0 < s ^ 2 + h₀ * kfPredVar Vbar x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (mul_nonneg hh₀ (kfPredVar_nonneg hVbar x))

private lemma vecMulVec_mulVec_vecMul (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix.vecMulVec (M *ᵥ u) (u ᵥ* M) = M * Matrix.vecMulVec u u * M := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Positive-definiteness of `Vbar⁻¹ + (h₀ / s²) • (x ⊗ xᵀ)` when `Vbar.PosDef` and `0 ≤ h₀`. -/
theorem posDef_inv_add_vecMulVec [DecidableEq ι] (s : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef) (x : EuclideanSpace ℝ ι) :
    (Vbar⁻¹ + (h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp).PosDef := by
  have hpsd : (Matrix.vecMulVec x.ofLp x.ofLp).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x.ofLp
  exact hVbar.inv.add_posSemidef (hpsd.smul (div_nonneg hh₀ (sq_nonneg s)))

/-- Sherman–Morrison covariance inversion yielding `kfCovUpdate s h₀ Vbar x`. -/
theorem inv_add_vecMulVec_eq_kfCovUpdate [DecidableEq ι] {s : ℝ} (hs : s ≠ 0) {h₀ : ℝ}
    (hh₀ : 0 ≤ h₀) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef) (x : EuclideanSpace ℝ ι) :
    ((h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹)⁻¹ = kfCovUpdate s h₀ Vbar x := by
  let _ := hVbar.isUnit.invertible
  have hden := (kfDenom_pos hs hh₀ hVbar.posSemidef x).ne'
  have hd : 1 + (h₀ / s ^ 2) * (x.ofLp ⬝ᵥ ((Vbar⁻¹)⁻¹ *ᵥ x.ofLp)) ≠ 0 := by
    rw [inv_inv_of_invertible Vbar, ← kfPredVar_def, show 1 + h₀ / s ^ 2 * kfPredVar Vbar x =
      (s ^ 2 + h₀ * kfPredVar Vbar x) / s ^ 2 by field_simp]
    exact div_ne_zero hden (pow_ne_zero 2 hs)
  rw [add_comm, Matrix.sherman_morrison_inv_add_smul_vecMulVec hVbar.inv.isUnit (h₀ / s ^ 2) hd,
    inv_inv_of_invertible Vbar, ← kfPredVar_def, vecMulVec_mulVec_vecMul Vbar x.ofLp,
    kfCovUpdate_def]; congr 2; field_simp

/-- Positive-definiteness of `kfCovUpdate s h₀ Vbar x`. -/
theorem posDef_kfCovUpdate {s : ℝ} (hs : s ≠ 0) {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {Vbar : Matrix ι ι ℝ}
    (hVbar : Vbar.PosDef) (x : EuclideanSpace ℝ ι) : (kfCovUpdate s h₀ Vbar x).PosDef := by
  let _ := Classical.decEq ι; rw [← inv_add_vecMulVec_eq_kfCovUpdate hs hh₀ hVbar x, add_comm]
  exact (posDef_inv_add_vecMulVec s hh₀ hVbar x).inv

variable [DecidableEq ι]

/-- Mode `μ_t = V_t (x_t (g₀ / s + (h₀ / s²) x_tᵀ θ₀) + V̄_t⁻¹ β_t μ_{t-1})` around `θ₀`. -/
noncomputable def kfLinearizedMode (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (kfCovUpdate s h₀ Vbar x *ᵥ
    (((g₀ / s + (h₀ / s ^ 2) * skillDiff x θ₀) • x).ofLp + Vbar⁻¹ *ᵥ (β_t • μ_prev).ofLp))
lemma kfLinearizedMode_def (s β_t g₀ h₀ : ℝ) (x μ_prev θ₀ : EuclideanSpace ℝ ι)
    (Vbar : Matrix ι ι ℝ) :
    kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar = WithLp.toLp 2 (kfCovUpdate s h₀ Vbar x *ᵥ
      (((g₀ / s + (h₀ / s ^ 2) * skillDiff x θ₀) • x).ofLp +
        Vbar⁻¹ *ᵥ (β_t • μ_prev).ofLp)) := by rfl

/-- Unique stationary-gradient characterization of `kfLinearizedMode`. -/
theorem kfQuadraticQGrad_eq_zero_iff {s : ℝ} (hs : s ≠ 0) (β_t g₀ : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (x μ_prev θ₀ : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef)
    (θ : EuclideanSpace ℝ ι) : kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ = 0 ↔
      θ = kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar := by
  let P := (h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹
  have hP : P.PosDef := by dsimp [P]; rw [add_comm]; exact posDef_inv_add_vecMulVec s hh₀ hVbar x
  let b := (g₀ / s + (h₀ / s ^ 2) * skillDiff x θ₀) • x + Vbar⁻¹.toEuclideanLin (β_t • μ_prev)
  have hmode : kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar = P⁻¹.toEuclideanLin b :=
    WithLp.ofLp_injective 2 <| by
      rw [kfLinearizedMode_def, ← inv_add_vecMulVec_eq_kfCovUpdate hs hh₀ hVbar x,
        ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]; congr 1
  have hPb : P.toEuclideanLin (kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar) = b := by
    rw [hmode, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hP.det_pos.ne' b
  have hgrad : kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ =
      -P.toEuclideanLin (θ - kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar) := by
    rw [kfQuadraticQGrad_eq_sub, map_sub, hPb]; dsimp only [b, P]; abel
  rw [hgrad, neg_eq_zero]; refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, sub_self, map_zero]⟩
  have hinv := congr_arg (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹) h0
  rw [← Matrix.toEuclideanCLM_apply, map_zero] at hinv; let _ := hP.isUnit.invertible
  have hcancel := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hP.inv.det_pos.ne'
    (θ - kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar)
  rw [inv_inv_of_invertible P] at hcancel; rw [hcancel] at hinv; exact sub_eq_zero.mp hinv

/-- Unique Fréchet stationary-point characterization of `kfLinearizedMode`. -/
theorem fderiv_kfQuadraticQ_eq_zero_iff {s : ℝ} (hs : s ≠ 0) (β_t ell₀ g₀ : ℝ) {h₀ : ℝ}
    (hh₀ : 0 ≤ h₀) (x μ_prev θ₀ : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef)
    (θ : EuclideanSpace ℝ ι) : fderiv ℝ (kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar) θ = 0 ↔
      θ = kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar := by
  rw [(hasFDerivAt_kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ hVbar.isHermitian θ).fderiv,
    ← kfQuadraticQGrad_eq_zero_iff hs β_t g₀ hh₀ x μ_prev θ₀ hVbar θ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  simpa [inner_self_eq_zero] using
    ContinuousLinearMap.ext_iff.mp h (kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar θ)

/-- Unique global maximizer theorem for `kfQuadraticQ`. -/
theorem isMaxOn_kfQuadraticQ_iff {s : ℝ} (hs : s ≠ 0) (β_t ell₀ g₀ : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (x μ_prev θ₀ : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef)
    (θ : EuclideanSpace ℝ ι) : IsMaxOn (kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar) Set.univ θ ↔
      θ = kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar := by
  let μ_t := kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar
  let P := (h₀ / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp + Vbar⁻¹
  have hP : P.PosDef := by dsimp [P]; rw [add_comm]; exact posDef_inv_add_vecMulVec s hh₀ hVbar x
  have hxx : (Matrix.vecMulVec x.ofLp x.ofLp).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hquad (u : EuclideanSpace ℝ ι) : kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar u =
      kfQuadraticQ s β_t ell₀ g₀ h₀ x μ_prev θ₀ Vbar μ_t -
        2⁻¹ * ⟪u - μ_t, P.toEuclideanLin (u - μ_t)⟫_ℝ := by
    let d := u - μ_t; have h0 : ⟪kfQuadraticQGrad s β_t g₀ h₀ x μ_prev θ₀ Vbar μ_t, d⟫_ℝ = 0 := by
      rw [(kfQuadraticQGrad_eq_zero_iff hs β_t g₀ hh₀ x μ_prev θ₀ hVbar μ_t).mpr rfl,
        inner_zero_left]
    rw [kfQuadraticQGrad_def] at h0; simp only [inner_sub_left, real_inner_smul_left] at h0
    rw [show u = μ_t + d by simp [d], kfQuadraticQ_apply, kfQuadraticQ_apply, ellTilde_def,
      ellTilde_def, show (s⁻¹ * g₀) • x = (g₀ / s) • x by rw [div_eq_inv_mul, mul_comm],
      show (μ_t + d) - θ₀ = (μ_t - θ₀) + d by abel,
      show (μ_t + d) - β_t • μ_prev = (μ_t - β_t • μ_prev) + d by abel]
    dsimp only [P, d]; simp only [add_sub_cancel_left, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm _ (u - μ_t), ← inner_toEuclideanLin_symm hxx (μ_t - θ₀) (u - μ_t),
      real_inner_comm (Vbar⁻¹.toEuclideanLin _) (u - μ_t),
      ← inner_toEuclideanLin_symm hVbar.inv.isHermitian (μ_t - β_t • μ_prev) (u - μ_t)]; linarith
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine ⟨fun hmax ↦ ?_, fun h u ↦ ?_⟩
  · by_contra hne; have hle := hmax μ_t; rw [hquad θ] at hle
    have hpos : 0 < ⟪θ - μ_t, P.toEuclideanLin (θ - μ_t)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simpa [star_trivial] using hP.dotProduct_mulVec_pos
        (fun h0 ↦ hne (WithLp.ofLp_injective 2 (sub_eq_zero.mp h0)))
    linarith
  · rw [h, hquad u]; have hnonneg : 0 ≤ ⟪u - μ_t, P.toEuclideanLin (u - μ_t)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (u - μ_t).ofLp
    linarith

/-- Newton / rank-one innovation reduction of `kfLinearizedMode`. -/
theorem kfLinearizedMode_eq_add_smul {s : ℝ} (hs : s ≠ 0) (β_t g₀ : ℝ) {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (x μ_prev θ₀ : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef) :
    kfLinearizedMode s β_t g₀ h₀ x μ_prev θ₀ Vbar = β_t • μ_prev +
      ((s * g₀ + h₀ * skillDiff x (θ₀ - β_t • μ_prev)) / (s ^ 2 + h₀ * kfPredVar Vbar x)) •
        WithLp.toLp 2 (Vbar *ᵥ x.ofLp) := by
  let α := (s * g₀ + h₀ * skillDiff x (θ₀ - β_t • μ_prev)) / (s ^ 2 + h₀ * kfPredVar Vbar x)
  let rhs := β_t • μ_prev + α • WithLp.toLp 2 (Vbar *ᵥ x.ofLp)
  symm; rw [← kfQuadraticQGrad_eq_zero_iff hs β_t g₀ hh₀ x μ_prev θ₀ hVbar rhs]
  have hden_ne := (kfDenom_pos hs hh₀ hVbar.posSemidef x).ne'
  have hVbar_cancel : Vbar⁻¹.toEuclideanLin (rhs - β_t • μ_prev) = α • x := by
    rw [show rhs - β_t • μ_prev = α • WithLp.toLp 2 (Vbar *ᵥ x.ofLp) by simp [rhs], map_smul]
    congr 1; apply WithLp.ofLp_injective 2
    rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hVbar.isUnit), Matrix.one_mulVec]
  have hinner_rhs : ⟪x, rhs - θ₀⟫_ℝ = α * kfPredVar Vbar x - skillDiff x (θ₀ - β_t • μ_prev) := by
    rw [show rhs - θ₀ = α • WithLp.toLp 2 (Vbar *ᵥ x.ofLp) - (θ₀ - β_t • μ_prev) by
      simp only [rhs]; abel, inner_sub_right, real_inner_smul_right, skillDiff_def]; congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, kfPredVar_def]
  rw [kfQuadraticQGrad_def, toEuclideanLin_vecMulVec_apply, hinner_rhs, hVbar_cancel, smul_smul,
    ← sub_smul, ← sub_smul]
  rw [show g₀ / s - h₀ / s ^ 2 * (α * kfPredVar Vbar x - skillDiff x (θ₀ - β_t • μ_prev)) - α = 0 by
    dsimp only [α]; field_simp; ring, zero_smul]

/-- Specializing `kfLinearizedMode` at `θ₀ = β_t • μ_prev` recovers `kfMeanUpdate`. -/
theorem kfLinearizedMode_at_pred_eq_kfMeanUpdate {s : ℝ} (hs : s ≠ 0) (β_t g₀ : ℝ) {h₀ : ℝ}
    (hh₀ : 0 ≤ h₀) (x μ_prev : EuclideanSpace ℝ ι) {Vbar : Matrix ι ι ℝ} (hVbar : Vbar.PosDef) :
    kfLinearizedMode s β_t g₀ h₀ x μ_prev (β_t • μ_prev) Vbar =
      kfMeanUpdate s β_t g₀ h₀ Vbar x μ_prev := by
  rw [kfLinearizedMode_eq_add_smul hs β_t g₀ hh₀ x μ_prev (β_t • μ_prev) hVbar,
    sub_self, skillDiff_zero_right, mul_zero, add_zero, kfMeanUpdate_def]

/-- Characterization of `kfStep` at `θ₀ = β_t • state.1`. -/
theorem kfStep_eq_linearizedMode_and_inv (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0) (β_t ε_t : ℝ)
    (x : EuclideanSpace ℝ ι) (y : Y) (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (hVbar : (kfPredCov β_t ε_t state.2).PosDef) (hh : 0 ≤ h (skillDiff x (β_t • state.1) / s) y) :
    kfStep g h s β_t ε_t x y state = (kfLinearizedMode s β_t (g (skillDiff x (β_t • state.1) / s) y)
      (h (skillDiff x (β_t • state.1) / s) y) x state.1 (β_t • state.1) (kfPredCov β_t ε_t state.2),
      ((h (skillDiff x (β_t • state.1) / s) y / s ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp +
        (kfPredCov β_t ε_t state.2)⁻¹)⁻¹) := by
  have hh' : 0 ≤ h (β_t * skillDiff x state.1 / s) y := by rwa [← skillDiff_smul_right]
  rw [kfStep_def, skillDiff_smul_right,
    kfLinearizedMode_at_pred_eq_kfMeanUpdate hs β_t _ hh' x state.1 hVbar,
    inv_add_vecMulVec_eq_kfCovUpdate hs hh' hVbar x]

/-- Characterization of `(kfStepReeval ...).2` as inverse precision matrix at `θ₀ = β_t • μ_t`. -/
theorem kfStepReeval_snd_eq_inv (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0) (β_t ε_t : ℝ)
    (x : EuclideanSpace ℝ ι) (y : Y) (state : EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (hVbar : (kfPredCov β_t ε_t state.2).PosDef) (hh : ∀ z, 0 ≤ h z y) :
    (kfStepReeval g h s β_t ε_t x y state).2 =
      ((h (skillDiff x (β_t • (kfStepReeval g h s β_t ε_t x y state).1) / s) y / s ^ 2) •
        Matrix.vecMulVec x.ofLp x.ofLp + (kfPredCov β_t ε_t state.2)⁻¹)⁻¹ := by
  rw [kfStepReeval_def]; dsimp only
  rw [skillDiff_smul_right, ← inv_add_vecMulVec_eq_kfCovUpdate hs (hh _) hVbar x]

/-- One-step `Matrix.PosDef` preservation for `kfStepReeval`. -/
theorem posDef_kfStepReeval_snd (g h : ℝ → Y → ℝ) {s : ℝ} (hs : s ≠ 0) {β_t ε_t : ℝ}
    (hβε : (β_t ≠ 0 ∧ 0 ≤ ε_t) ∨ 0 < ε_t) (x : EuclideanSpace ℝ ι) (y : Y)
    {state : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hV : state.2.PosDef) (hh : ∀ z, 0 ≤ h z y) :
    (kfStepReeval g h s β_t ε_t x y state).2.PosDef := by
  rw [kfStepReeval_def]; exact posDef_kfCovUpdate hs (hh _) (posDef_kfPredCov_of_or hβε hV) x

private lemma posDef_kfSeqFrom_snd (g h : ℝ → Y → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y)
    (β : ℕ → ℝ) {s v₀ : ℝ} (hs : s ≠ 0) (hv₀ : 0 < v₀) {ε : ℕ → ℝ} (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ ε t) ∨ 0 < ε t) (μ₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    (kfSeqFrom g h x y β s v₀ ε μ₀ t).2.PosDef := by
  induction t with
  | zero => rw [kfSeqFrom_zero]; exact Matrix.PosDef.one.smul hv₀
  | succ t ih => rw [kfSeqFrom_succ, kfStep_def]; exact
      posDef_kfCovUpdate hs (hh _ (y t)) (posDef_kfPredCov_of_or (hβε t) ih) (x t)

/-- Recursive `Matrix.PosDef` preservation for `kfCov` at every step `t : ℕ`. -/
theorem posDef_kfCov (g h : ℝ → Y → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    {s v₀ : ℝ} (hs : s ≠ 0) (hv₀ : 0 < v₀) (ε : ℝ) (hh : ∀ z y, 0 ≤ h z y)
    (hβε : ∀ t, (β t ≠ 0 ∧ 0 ≤ driftVarStep ε τ t) ∨ 0 < driftVarStep ε τ t) (t : ℕ) :
    (kfCov g h x y β τ s v₀ ε t).PosDef :=
  kfCov_def g h x y β τ s v₀ ε t ▸ posDef_kfSeqFrom_snd g h x y β hs hv₀ hh hβε 0 t

end KalmanUpdate
end Papers.arxiv_2104_14012

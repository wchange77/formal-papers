module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.GridLocality
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Bayesian Image Deblurring Potentials, Posteriors, Moments, and Block Marginals

Discrete isotropic total variation, Gaussian deblurring likelihood, nonsmooth and smoothed total
variation priors, Boltzmann posterior densities and probability measures, polynomial moment
integrability, finite first Wasserstein moments, and block marginal distributions on
`EuclideanSpace ℝ (Fin n × Fin n)`.

## Main declarations

* `Papers.«arxiv-2409.09810».discreteTV`: discrete isotropic total variation functional with
  seminorm properties, Lipschitz bounds, single-pixel perturbation bound `≤ 4 |t|`, and Poincaré
  coercivity `‖x‖ ≤ n * discreteTV x`.
* `Papers.«arxiv-2409.09810».likelihoodPotential`: Gaussian observation potential
  `(lam / 2) * ‖y - A x‖²`, smoothness `ContDiff ℝ ⊤`, exact gradient and Hessian formulas,
  vanishing 3rd/4th Fréchet derivatives, and strong convexity under block diagonal dominance.
* `Papers.«arxiv-2409.09810».tvPriorPotential`, `Papers.«arxiv-2409.09810».smoothedTVPotential`:
  exact and `ε`-smoothed total variation prior potentials, monotonicity, `O(n² √ε)` uniform error,
  and convergence as `ε → 0⁺`.
* `Papers.«arxiv-2409.09810».posteriorDensity`, `Papers.«arxiv-2409.09810».posteriorMeasure`,
  `Papers.«arxiv-2409.09810».smoothedPosteriorDensity`,
  `Papers.«arxiv-2409.09810».smoothedPosteriorMeasure`,
  `Papers.«arxiv-2409.09810».posteriorBlockMarginal`,
  `Papers.«arxiv-2409.09810».smoothedPosteriorBlockMarginal`: Boltzmann densities, normalized
  posterior probability measures, and `m × m` block marginals, with partition-function positivity
  and finiteness, `IsProbabilityMeasure`, polynomial moment integrability, and `HasFiniteMoment 1`
  under both positive-prior (`0 ≤ lam`, `0 < δ`) and block-dominant (`0 < lam`, `0 ≤ δ`) regimes.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 2.1 (`\label{eq:TV}`, `\label{eq:like}`,
  `\label{eq:TV_prior}`, `\label{eq:pos}`, lines 270–319): discrete total variation, Gaussian
  likelihood, TV prior, and composite Bayesian posterior.
* Section 3 (`\label{eq:approxTV}`, `\label{eq:smooth_pos_expl}`, `\label{thm:TV_ApproxErr}`,
  lines 409–455): `ε`-smoothed TV potential, smoothed posterior `π_ε`, and block marginals
  `π_i`, `π_{ε,i}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

/-! ### Section 1: Discrete Total Variation (`discreteTV`) -/

section DiscreteTV

/-- Pointwise bound `‖pixelDiffVec α x‖ ≤ 2 * ‖x‖` at every pixel `α`. -/
theorem norm_pixelDiffVec_le {n : ℕ} (α : Fin n × Fin n) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖pixelDiffVec α x‖ ≤ 2 * ‖x‖ := by
  have hrow : ∀ D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
      ‖WithLp.toLp 2 (D α)‖ ≤ Real.sqrt 2 → ((D *ᵥ x.ofLp) α) ^ 2 ≤ 2 * ‖x‖ ^ 2 := fun D hD ↦ by
    have hin : (D *ᵥ x.ofLp) α = ⟪WithLp.toLp 2 (D α), x⟫_ℝ := by
      simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hle : |(D *ᵥ x.ofLp) α| ≤ Real.sqrt 2 * ‖x‖ := hin ▸ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg x))
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hle
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_pixelDiffVec_sq]
  linarith [hrow (vertDiff n) (norm_row_vertDiff_le_sqrt_two n α),
    hrow (horizDiff n) (norm_row_horizDiff_le_sqrt_two n α)]

/-- Operator norm bound `‖pixelDiffCLM α‖ ≤ 2`. -/
theorem opNorm_pixelDiffCLM_le_two {n : ℕ} (α : Fin n × Fin n) : ‖pixelDiffCLM α‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [← pixelDiffVec_def]; exact norm_pixelDiffVec_le α x

/-- Global Parseval bound `∑ α, ‖pixelDiffVec α x‖ ^ 2 ≤ 8 * ‖x‖ ^ 2` independent of `n`. -/
theorem sum_norm_pixelDiffVec_sq_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖ ^ 2 ≤ 8 * ‖x‖ ^ 2 := by
  have hsum : ∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (vertDiff n) x‖ ^ 2 +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (horizDiff n) x‖ ^ 2 := by
    simp_rw [norm_pixelDiffVec_sq, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq,
      Matrix.ofLp_toEuclideanCLM]
  have hsq : ∀ D : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ 2 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := fun D hD ↦ by
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D x‖ ≤ 2 * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg x))
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle).trans_eq (by ring)
  linarith [hsq (vertDiff n) (norm_toEuclideanCLM_vertDiff_le_two n),
    hsq (horizDiff n) (norm_toEuclideanCLM_horizDiff_le_two n)]

/-- Discrete isotropic total variation `∑ α, ‖pixelDiffVec α x‖` on `n × n` Euclidean images. -/
noncomputable def discreteTV {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  ∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖

/-- Defining formula for `discreteTV`. -/
theorem discreteTV_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteTV x = ∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖ := by rfl

/-- Nonnegativity of `discreteTV`. -/
theorem discreteTV_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) : 0 ≤ discreteTV x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =] theorem discreteTV_zero {n : ℕ} :
    discreteTV (0 : EuclideanSpace ℝ (Fin n × Fin n)) = 0 := by
  simp [discreteTV_def, pixelDiffVec_def]

/-- Positive homogeneity `discreteTV (c • x) = |c| * discreteTV x`. -/
theorem discreteTV_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteTV (c • x) = |c| * discreteTV x := by
  simp only [discreteTV_def, pixelDiffVec_def, map_smul, norm_smul, Real.norm_eq_abs,
    ← Finset.mul_sum]

@[simp, grind =] theorem discreteTV_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteTV (-x) = discreteTV x := by simpa using discreteTV_smul (-1 : ℝ) x

/-- Subadditivity `discreteTV (x + z) ≤ discreteTV x + discreteTV z`. -/
theorem discreteTV_add_le {n : ℕ} (x z : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteTV (x + z) ≤ discreteTV x + discreteTV z := by
  rw [discreteTV_def, discreteTV_def, discreteTV_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [pixelDiffVec_def, pixelDiffVec_def, pixelDiffVec_def, map_add]; exact norm_add_le _ _

private lemma abs_discreteTV_sub_le_sub {n : ℕ} (x z : EuclideanSpace ℝ (Fin n × Fin n)) :
    |discreteTV x - discreteTV z| ≤ discreteTV (x - z) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := discreteTV_add_le (x - z) z; rw [sub_add_cancel] at h; linarith
  · have h := discreteTV_add_le (z - x) x
    rw [sub_add_cancel, ← neg_sub x z, discreteTV_neg] at h; linarith

/-- Sharp global upper bound `discreteTV x ≤ 2 * √2 * n * ‖x‖`. -/
theorem discreteTV_le_mul_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteTV x ≤ 2 * Real.sqrt 2 * n * ‖x‖ := by
  refine (sq_le_sq₀ (discreteTV_nonneg x) (by positivity)).mp ?_
  rw [discreteTV_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun _ ↦ (1 : ℝ)) (fun α ↦ ‖pixelDiffVec α x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
  calc (∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖) ^ 2
      ≤ ((n : ℝ) * n) * ∑ α : Fin n × Fin n, ‖pixelDiffVec α x‖ ^ 2 := hcs
    _ ≤ ((n : ℝ) * n) * (8 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_norm_pixelDiffVec_sq_le x) (by positivity)
    _ = (2 * Real.sqrt 2 * n * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Global Lipschitz estimate `|discreteTV x - discreteTV z| ≤ 2 * √2 * n * ‖x - z‖`. -/
theorem abs_discreteTV_sub_le {n : ℕ} (x z : EuclideanSpace ℝ (Fin n × Fin n)) :
    |discreteTV x - discreteTV z| ≤ 2 * Real.sqrt 2 * n * ‖x - z‖ :=
  (abs_discreteTV_sub_le_sub x z).trans (discreteTV_le_mul_norm (x - z))

/-- Rational-constant global Lipschitz bound `|discreteTV x - discreteTV z| ≤ 4 * n * ‖x - z‖`. -/
theorem abs_discreteTV_sub_le_four_mul {n : ℕ} (x z : EuclideanSpace ℝ (Fin n × Fin n)) :
    |discreteTV x - discreteTV z| ≤ 4 * n * ‖x - z‖ := by
  have hsqrt : Real.sqrt 2 ≤ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 2) (by positivity)).mp
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  exact (abs_discreteTV_sub_le x z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) (norm_nonneg _))

/-- Continuity of `discreteTV` on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem continuous_discreteTV {n : ℕ} :
    Continuous (discreteTV : EuclideanSpace ℝ (Fin n × Fin n) → ℝ) := by
  rw [funext discreteTV_def]; simp_rw [pixelDiffVec_def]; fun_prop

/-- Single-pixel perturbation bound
`|discreteTV (x + EuclideanSpace.single γ t) - discreteTV x| ≤ 4 * |t|`. -/
theorem abs_discreteTV_add_single_sub_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n))
    (γ : Fin n × Fin n) (t : ℝ) :
    |discreteTV (x + EuclideanSpace.single γ t) - discreteTV x| ≤ 4 * |t| := by
  calc |discreteTV (x + EuclideanSpace.single γ t) - discreteTV x|
      ≤ discreteTV (x + EuclideanSpace.single γ t - x) := abs_discreteTV_sub_le_sub _ _
    _ = discreteTV (EuclideanSpace.single γ t) := by rw [add_sub_cancel_left]
    _ ≤ 4 * |t| := sum_norm_pixelDiffVec_single_le γ t

/-- Zero-boundary Poincaré coercivity `‖x‖ ≤ n * discreteTV x`. -/
theorem norm_le_mul_discreteTV {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖x‖ ≤ n * discreteTV x := by
  refine (norm_le_mul_sum_abs_vertDiff x).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  rw [discreteTV_def]
  refine Finset.sum_le_sum fun α _ ↦ (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, norm_pixelDiffVec_sq]; linarith [sq_nonneg ((horizDiff n *ᵥ x.ofLp) α)]

/-- Global convexity of `discreteTV`. -/
theorem convexOn_discreteTV {n : ℕ} :
    ConvexOn ℝ Set.univ (discreteTV : EuclideanSpace ℝ (Fin n × Fin n) → ℝ) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ ?_⟩
  calc discreteTV (a • x + b • z) ≤ discreteTV (a • x) + discreteTV (b • z) := discreteTV_add_le _ _
    _ = a * discreteTV x + b * discreteTV z := by
      rw [discreteTV_smul, discreteTV_smul, abs_of_nonneg ha, abs_of_nonneg hb]

end DiscreteTV

/-! ### Section 2: Gaussian Observation Likelihood Potential (`likelihoodPotential`) -/

section LikelihoodPotential

/-- Gaussian observation negative log-likelihood potential `(lam / 2) * ‖y - A x‖ ^ 2`. -/
noncomputable def likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  (lam / 2) * ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2

/-- Defining formula for `likelihoodPotential`. -/
theorem likelihoodPotential_def {n : ℕ} (lam : ℝ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    likelihoodPotential lam A y x =
      (lam / 2) * ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 := by rfl

/-- Nonnegativity of `likelihoodPotential` for `0 ≤ lam`. -/
theorem likelihoodPotential_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    0 ≤ likelihoodPotential lam A y x := by rw [likelihoodPotential_def]; positivity

/-- Smoothness `ContDiff ℝ ⊤` of `likelihoodPotential lam A y`. -/
theorem contDiff_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ContDiff ℝ ⊤ (likelihoodPotential lam A y) := by
  have hsub : ContDiff ℝ ⊤ (fun x ↦ y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x) :=
    contDiff_const.sub (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff
  have hsq : ContDiff ℝ ⊤ (fun x ↦ ∑ α : Fin n × Fin n,
      (EuclideanSpace.proj α (y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x)) ^ 2) :=
    ContDiff.sum fun α _ ↦ (((EuclideanSpace.proj α).contDiff.comp hsub).pow 2)
  have heq : likelihoodPotential lam A y = fun x ↦ (lam / 2) * ∑ α : Fin n × Fin n,
      (EuclideanSpace.proj α (y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x)) ^ 2 := by
    ext x; rw [likelihoodPotential_def, EuclideanSpace.real_norm_sq_eq]; rfl
  rw [heq]; exact contDiff_const.mul hsq

/-- Continuity of `likelihoodPotential lam A y`. -/
theorem continuous_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    Continuous (likelihoodPotential lam A y) :=
  (contDiff_likelihoodPotential lam A y).continuous

private lemma adjoint_toEuclideanCLM_eq_transpose {n : ℕ}
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
  have hstar : Aᵀ = star A := by ext; simp [Matrix.star_apply]
  rw [hstar, map_star]; rfl

/-- Exact `HasGradientAt` formula for `likelihoodPotential lam A y`. -/
theorem hasGradientAt_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasGradientAt (likelihoodPotential lam A y)
      (lam • Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y)) x := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have heq : likelihoodPotential lam A y = fun z ↦ (lam / 2) * ‖L z - y‖ ^ 2 := by
    ext z; rw [likelihoodPotential_def, norm_sub_rev]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (((hasGradientAt_norm_sq_sub y (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_mul
    (lam / 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, ← adjoint_toEuclideanCLM_eq_transpose A,
    ContinuousLinearMap.adjoint_inner_left]
  ring

@[simp, grind =] theorem gradient_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∇ (likelihoodPotential lam A y) x =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y) :=
  (hasGradientAt_likelihoodPotential lam A y x).gradient

/-- Exact `HasFDerivAt` formula for the gradient of `likelihoodPotential lam A y`. -/
theorem hasFDerivAt_gradient_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasFDerivAt (∇ (likelihoodPotential lam A y))
      (lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)) x := by
  have heq : ∇ (likelihoodPotential lam A y) =
      fun z ↦ (lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)) z -
        lam • Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ y := by
    ext z; simp only [gradient_likelihoodPotential, map_sub, smul_sub, map_mul, smul_apply,
      mul_apply_eq_comp]
  rw [heq]
  simpa using ((lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).hasFDerivAt (x := x)).sub_const
    (lam • Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ y)

@[simp, grind =] theorem fderiv_gradient_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    fderiv ℝ (∇ (likelihoodPotential lam A y)) x =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) :=
  (hasFDerivAt_gradient_likelihoodPotential lam A y x).fderiv

private lemma iteratedFDeriv_succ_three_likelihoodPotential {n : ℕ} (k : ℕ) (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    iteratedFDeriv ℝ ((k + 1 + 1) + 1) (likelihoodPotential lam A y) x = 0 := by
  let C₂ := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n × Fin n))).toContinuousLinearMap.comp
      (lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A))
  have hdiff := (contDiff_likelihoodPotential lam A y).differentiable (by simp)
  have hf2 : fderiv ℝ (fderiv ℝ (likelihoodPotential lam A y)) = fun _ ↦ C₂ := by
    ext z u v
    have hf1 : fderiv ℝ (likelihoodPotential lam A y) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin n))).toContinuousLinearMap ∘
          ∇ (likelihoodPotential lam A y) := by
      ext w q; exact DFunLike.congr_fun ((hdiff w).hasGradientAt.hasFDerivAt.fderiv) q
    rw [hf1, ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n × Fin n))).toContinuousLinearMap.hasFDerivAt.comp z
        (hasFDerivAt_gradient_likelihoodPotential lam A y z)).fderiv]
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hk : iteratedFDeriv ℝ (k + 1 + 1) (fderiv ℝ (likelihoodPotential lam A y)) x = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hf2]
    have h0 := congr_fun (iteratedFDeriv_succ_const (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n × Fin n)) k C₂) x
    rw [h0]; simp only [Pi.zero_apply, map_zero]
  rw [hk, map_zero]

/-- The third Fréchet derivative of `likelihoodPotential lam A y` vanishes identically. -/
@[simp, grind =] theorem iteratedFDeriv_three_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    iteratedFDeriv ℝ 3 (likelihoodPotential lam A y) x = 0 :=
  iteratedFDeriv_succ_three_likelihoodPotential 0 lam A y x

/-- The fourth Fréchet derivative of `likelihoodPotential lam A y` vanishes identically. -/
@[simp, grind =] theorem iteratedFDeriv_four_likelihoodPotential {n : ℕ} (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    iteratedFDeriv ℝ 4 (likelihoodPotential lam A y) x = 0 :=
  iteratedFDeriv_succ_three_likelihoodPotential 1 lam A y x

/-- Quadratic Hessian lower bound `lam * c * ‖v‖ ^ 2 ≤ ⟪v, D²(likelihoodPotential)(x) v⟫_ℝ` under
`0 ≤ lam` and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem inner_fderiv_gradient_likelihoodPotential_ge {n m : ℕ} {hm : m ∣ n} {lam c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 ≤ lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y x v : EuclideanSpace ℝ (Fin n × Fin n)) :
    lam * c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ (likelihoodPotential lam A y)) x v⟫_ℝ := by
  rw [fderiv_gradient_likelihoodPotential, smul_apply, inner_smul_right, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC.inner_ge v) hlam

/-- Global quadratic coercivity
`(lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤ likelihoodPotential lam A y x` under `0 ≤ lam` and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem likelihoodPotential_ge_norm_sq {n m : ℕ} {hm : m ∣ n} {lam c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 ≤ lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (lam * c / 4) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 ≤ likelihoodPotential lam A y x := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hAx_sq : c * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 := by
    calc c * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) x⟫_ℝ := hC.inner_ge x
      _ = ‖L x‖ ^ 2 := by
        rw [map_mul, mul_apply_eq_comp, ← adjoint_toEuclideanCLM_eq_transpose A,
          ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have htri : ‖L x‖ ≤ ‖y - L x‖ + ‖y‖ := by
    simpa [sub_sub_cancel, add_comm] using norm_sub_le y (y - L x)
  have hsq : (1 / 2 : ℝ) * ‖L x‖ ^ 2 - ‖y‖ ^ 2 ≤ ‖y - L x‖ ^ 2 := by
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    nlinarith [sq_nonneg (‖y - L x‖ - ‖y‖)]
  rw [likelihoodPotential_def]; change _ ≤ (lam / 2) * ‖y - L x‖ ^ 2
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ lam / 2 by positivity),
    mul_le_mul_of_nonneg_left hAx_sq (show 0 ≤ lam / 4 by positivity)]

/-- Exact strong convexity `StrongConvexOn Set.univ (lam * c) (likelihoodPotential lam A y)` under
`0 ≤ lam` and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem strongConvexOn_likelihoodPotential {n m : ℕ} {hm : m ∣ n} {lam c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 ≤ lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    StrongConvexOn Set.univ (lam * c) (likelihoodPotential lam A y) := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hdiff : (lam * c) * ‖x - z‖ ^ 2 ≤ lam * ‖L (x - z)‖ ^ 2 := by
    have hge := hC.inner_ge (x - z)
    rw [map_mul, mul_apply_eq_comp, ← adjoint_toEuclideanCLM_eq_transpose A,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hge
    nlinarith
  have hpar : ∀ u v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := fun u v ↦ by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm v u]
    ring
  have h1 : y - L (a • x + b • z) = a • (y - L x) + b • (y - L z) := by
    conv_lhs => rw [show y = a • y + b • y by rw [← add_smul, hab, one_smul]]
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
  have h2 : (y - L x) - (y - L z) = -(L (x - z)) := by rw [map_sub]; abel
  dsimp only; rw [likelihoodPotential_def, likelihoodPotential_def, likelihoodPotential_def]
  change (lam / 2) * ‖y - L (a • x + b • z)‖ ^ 2 - (lam * c / 2) * ‖a • x + b • z‖ ^ 2 ≤
    a * ((lam / 2) * ‖y - L x‖ ^ 2 - (lam * c / 2) * ‖x‖ ^ 2) +
      b * ((lam / 2) * ‖y - L z‖ ^ 2 - (lam * c / 2) * ‖z‖ ^ 2)
  rw [h1, hpar (y - L x) (y - L z), hpar x z, h2, norm_neg]
  nlinarith [mul_le_mul_of_nonneg_left hdiff (mul_nonneg ha hb)]

end LikelihoodPotential

/-! ### Section 3: Exact and Smoothed Total Variation Prior Potentials -/

section TVPriorPotentials

/-- Nonsmooth TV prior potential `δ * discreteTV x`. -/
noncomputable def tvPriorPotential {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  δ * discreteTV x

/-- Defining formula for `tvPriorPotential`. -/
theorem tvPriorPotential_def {n : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    tvPriorPotential δ x = δ * discreteTV x := by rfl

/-- Nonnegativity of `tvPriorPotential δ x` for `0 ≤ δ`. -/
theorem tvPriorPotential_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : 0 ≤ tvPriorPotential δ x :=
  mul_nonneg hδ (discreteTV_nonneg x)

/-- Continuity of `tvPriorPotential δ`. -/
theorem continuous_tvPriorPotential {n : ℕ} (δ : ℝ) :
    Continuous (tvPriorPotential δ : EuclideanSpace ℝ (Fin n × Fin n) → ℝ) :=
  continuous_const.mul continuous_discreteTV

/-- `ε`-smoothed total variation prior potential
`δ * ∑ α, Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)`. -/
noncomputable def smoothedTVPotential {n : ℕ} (δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  δ * ∑ α : Fin n × Fin n, Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)

/-- Defining formula for `smoothedTVPotential`. -/
theorem smoothedTVPotential_def {n : ℕ} (δ ε : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedTVPotential δ ε x =
      δ * ∑ α : Fin n × Fin n, Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := by rfl

/-- Nonnegativity of `smoothedTVPotential δ ε x` for `0 ≤ δ`. -/
theorem smoothedTVPotential_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : 0 ≤ smoothedTVPotential δ ε x :=
  mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- At `ε = 0`, `smoothedTVPotential δ 0 x` recovers `tvPriorPotential δ x`. -/
@[simp, grind =] theorem smoothedTVPotential_zero {n : ℕ} (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : smoothedTVPotential δ 0 x = tvPriorPotential δ x := by
  rw [smoothedTVPotential_def, tvPriorPotential_def, discreteTV_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- Lower bound `tvPriorPotential δ x ≤ smoothedTVPotential δ ε x` for `0 ≤ δ` and `0 ≤ ε`. -/
theorem tvPriorPotential_le_smoothedTVPotential {n : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    tvPriorPotential δ x ≤ smoothedTVPotential δ ε x := by
  rw [tvPriorPotential_def, discreteTV_def, smoothedTVPotential_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) hδ
  calc ‖pixelDiffVec α x‖ = Real.sqrt (‖pixelDiffVec α x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

/-- Uniform upper approximation error
`smoothedTVPotential δ ε x - tvPriorPotential δ x ≤ δ * (n ^ 2 : ℝ) * Real.sqrt ε` for `0 ≤ δ`
and `0 ≤ ε`. -/
theorem smoothedTVPotential_sub_tvPriorPotential_le {n : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedTVPotential δ ε x - tvPriorPotential δ x ≤ δ * (n ^ 2 : ℝ) * Real.sqrt ε := by
  rw [smoothedTVPotential_def, tvPriorPotential_def, discreteTV_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hpw : ∀ α : Fin n × Fin n,
      Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) - ‖pixelDiffVec α x‖ ≤ Real.sqrt ε := fun α ↦ by
    have hle : Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) ≤ ‖pixelDiffVec α x‖ + Real.sqrt ε := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hε]
      linarith [mul_nonneg (norm_nonneg (pixelDiffVec α x)) (Real.sqrt_nonneg ε)]
    linarith
  calc δ * ∑ α : Fin n × Fin n, (Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) - ‖pixelDiffVec α x‖)
      ≤ δ * ∑ _α : Fin n × Fin n, Real.sqrt ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hpw α) hδ
    _ = δ * (n ^ 2 : ℝ) * Real.sqrt ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-- Continuity of `smoothedTVPotential δ ε` in the image `x`. -/
theorem continuous_smoothedTVPotential {n : ℕ} (δ ε : ℝ) :
    Continuous (smoothedTVPotential δ ε : EuclideanSpace ℝ (Fin n × Fin n) → ℝ) := by
  rw [funext (smoothedTVPotential_def δ ε)]; simp_rw [pixelDiffVec_def]; fun_prop

/-- Pointwise convergence `smoothedTVPotential δ ε x → tvPriorPotential δ x` as `ε → 0⁺`. -/
theorem tendsto_smoothedTVPotential_nhdsWithin_zero {n : ℕ} (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    Filter.Tendsto (fun ε ↦ smoothedTVPotential δ ε x) (𝓝[>] 0) (𝓝 (tvPriorPotential δ x)) := by
  have hcont : Continuous (fun ε ↦ smoothedTVPotential δ ε x) := by
    unfold smoothedTVPotential; fun_prop
  rw [← smoothedTVPotential_zero δ x]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end TVPriorPotentials

/-! ### Section 4: Boltzmann Posteriors, Partition Functions, Moments, and Block Marginals -/

section PosteriorsAndMoments

/-- Unnormalized Boltzmann density of the nonsmooth TV posterior (`\label{eq:pos}`). -/
noncomputable def posteriorDensity {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-likelihoodPotential lam A y x - tvPriorPotential δ x))

/-- Defining formula for `posteriorDensity`. -/
theorem posteriorDensity_def {n : ℕ} (lam δ : ℝ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n × Fin n)) : posteriorDensity lam δ A y x =
      ENNReal.ofReal (Real.exp (-likelihoodPotential lam A y x - tvPriorPotential δ x)) := by rfl

/-- Normalized Bayesian posterior measure on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def posteriorMeasure {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) : Measure (EuclideanSpace ℝ (Fin n × Fin n)) :=
  normalizedDensityMeasure volume (posteriorDensity lam δ A y)

/-- Defining formula for `posteriorMeasure`. -/
theorem posteriorMeasure_def {n : ℕ} (lam δ : ℝ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    posteriorMeasure lam δ A y = normalizedDensityMeasure volume (posteriorDensity lam δ A y) := by
  rfl

/-- Unnormalized Boltzmann density of the `ε`-smoothed TV posterior
(`\label{eq:smooth_pos_expl}`). -/
noncomputable def smoothedPosteriorDensity {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-likelihoodPotential lam A y x - smoothedTVPotential δ ε x))

/-- Defining formula for `smoothedPosteriorDensity`. -/
theorem smoothedPosteriorDensity_def {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedPosteriorDensity lam δ ε A y x =
      ENNReal.ofReal (Real.exp (-likelihoodPotential lam A y x - smoothedTVPotential δ ε x)) := by
  rfl

/-- Normalized `ε`-smoothed Bayesian posterior measure on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
noncomputable def smoothedPosteriorMeasure {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) : Measure (EuclideanSpace ℝ (Fin n × Fin n)) :=
  normalizedDensityMeasure volume (smoothedPosteriorDensity lam δ ε A y)

/-- Defining formula for `smoothedPosteriorMeasure`. -/
theorem smoothedPosteriorMeasure_def {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedPosteriorMeasure lam δ ε A y =
      normalizedDensityMeasure volume (smoothedPosteriorDensity lam δ ε A y) := by rfl

/-- Marginal distribution `π_i` of `posteriorMeasure` on the `i`-th `m × m` block. -/
noncomputable def posteriorBlockMarginal {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin m)) :=
  (posteriorMeasure lam δ A y).map (imageBlock hm i)

/-- Defining formula for `posteriorBlockMarginal`. -/
theorem posteriorBlockMarginal_def {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    posteriorBlockMarginal hm lam δ A y i =
      (posteriorMeasure lam δ A y).map (imageBlock hm i) := by rfl

/-- Marginal distribution `π_{ε,i}` of `smoothedPosteriorMeasure` on the `i`-th `m × m` block. -/
noncomputable def smoothedPosteriorBlockMarginal {n m : ℕ} (hm : m ∣ n) (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    Measure (EuclideanSpace ℝ (Fin m × Fin m)) :=
  (smoothedPosteriorMeasure lam δ ε A y).map (imageBlock hm i)

/-- Defining formula for `smoothedPosteriorBlockMarginal`. -/
theorem smoothedPosteriorBlockMarginal_def {n m : ℕ} (hm : m ∣ n) (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    smoothedPosteriorBlockMarginal hm lam δ ε A y i =
      (smoothedPosteriorMeasure lam δ ε A y).map (imageBlock hm i) := by rfl

/-- Measurability of `posteriorDensity lam δ A y`. -/
theorem measurable_posteriorDensity {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    Measurable (posteriorDensity lam δ A y) :=
  (Real.continuous_exp.comp ((continuous_likelihoodPotential lam A y).neg.sub
    (continuous_tvPriorPotential δ))).measurable.ennreal_ofReal

/-- Measurability of `smoothedPosteriorDensity lam δ ε A y`. -/
theorem measurable_smoothedPosteriorDensity {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    Measurable (smoothedPosteriorDensity lam δ ε A y) :=
  (Real.continuous_exp.comp ((continuous_likelihoodPotential lam A y).neg.sub
    (continuous_smoothedTVPotential δ ε))).measurable.ennreal_ofReal

/-- Pointwise finiteness `posteriorDensity lam δ A y x ≠ ⊤`. -/
theorem posteriorDensity_ne_top {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    posteriorDensity lam δ A y x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Pointwise finiteness `smoothedPosteriorDensity lam δ ε A y x ≠ ⊤`. -/
theorem smoothedPosteriorDensity_ne_top {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedPosteriorDensity lam δ ε A y x ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma posteriorDensity_eq_exp_neg {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    posteriorDensity lam δ A y = fun x ↦ ENNReal.ofReal
      (Real.exp (-(likelihoodPotential lam A y x + tvPriorPotential δ x))) := by
  ext x; rw [posteriorDensity_def]; congr 2; ring

private lemma smoothedPosteriorDensity_eq_exp_neg {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedPosteriorDensity lam δ ε A y = fun x ↦ ENNReal.ofReal
      (Real.exp (-(likelihoodPotential lam A y x + smoothedTVPotential δ ε x))) := by
  ext x; rw [smoothedPosteriorDensity_def]; congr 2; ring

private lemma lintegral_boltzmann_pos {n : ℕ} {V : EuclideanSpace ℝ (Fin n × Fin n) → ℝ}
    (hV : Continuous V) : 0 < ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  rw [lintegral_pos_iff_support hm]
  have hsupp : Function.support (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) = Set.univ := by
    ext x; simp [Function.mem_support, Real.exp_pos]
  rw [hsupp]; exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma integrable_exp_neg_mul_norm_pow_of_linear_growth {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n × Fin n) → ℝ} (hV : Continuous V)
    {a C : ℝ} (ha : 0 < a) (hcoerc : ∀ x, a * ‖x‖ - C ≤ V x) (k : ℕ) :
    Integrable (fun x ↦ Real.exp (-V x) * ‖x‖ ^ k) volume := by
  have hb : 0 < a / 2 := half_pos ha
  let K : ℝ := (k.factorial : ℝ) / (a / 2) ^ k * Real.exp C
  refine ((integrable_exp_neg_mul_norm volume hb).const_mul K).mono'
    (((Real.continuous_exp.comp hV.neg).mul (continuous_norm.pow k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (norm_nonneg x) k))]
  have hpow : ‖x‖ ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * ‖x‖) := by
    have hfac := Real.pow_div_factorial_le_exp ((a / 2) * ‖x‖) (mul_nonneg hb.le (norm_nonneg x)) k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos), mul_pow] at hfac
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb k)]; linarith
  have hexp : Real.exp (-V x) ≤ Real.exp C * Real.exp (-(a * ‖x‖)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hcoerc x])
  have hmul_exp : Real.exp (-(a * ‖x‖)) * Real.exp ((a / 2) * ‖x‖) =
      Real.exp (-((a / 2) * ‖x‖)) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-V x) * ‖x‖ ^ k
      ≤ (Real.exp C * Real.exp (-(a * ‖x‖))) *
          (((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * ‖x‖)) :=
        mul_le_mul hexp hpow (pow_nonneg (norm_nonneg x) k) (by positivity)
    _ = K * (Real.exp (-(a * ‖x‖)) * Real.exp ((a / 2) * ‖x‖)) := by dsimp [K]; ring
    _ = K * Real.exp (-((a / 2) * ‖x‖)) := by rw [hmul_exp]

private lemma lintegral_boltzmann_ne_top_of_linear_growth {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n × Fin n) → ℝ} (hV : Continuous V)
    {a C : ℝ} (ha : 0 < a) (hcoerc : ∀ x, a * ‖x‖ - C ≤ V x) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume ≠ ⊤ := by
  have hint := integrable_exp_neg_mul_norm_pow_of_linear_growth hV ha hcoerc 0
  simp only [pow_zero, mul_one] at hint
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
    Real.exp_nonneg (-V x))).mp hint.hasFiniteIntegral |>.ne

private lemma integrable_norm_pow_normalizedBoltzmann_of_linear_growth {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n × Fin n) → ℝ} (hV : Continuous V)
    {a C : ℝ} (ha : 0 < a) (hcoerc : ∀ x, a * ‖x‖ - C ≤ V x) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k)
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) :=
    (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  rw [integrable_normalizedDensityMeasure_iff hm (lintegral_boltzmann_pos hV)
    (lintegral_boltzmann_ne_top_of_linear_growth hV ha hcoerc)]
  refine (integrable_exp_neg_mul_norm_pow_of_linear_growth hV ha hcoerc k).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private lemma hasFiniteMoment_one_of_integrable_norm {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) μ) : HasFiniteMoment 1 μ := by
  rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 μ]
  have hfin := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall norm_nonneg)).mp
    hint.hasFiniteIntegral
  refine (lintegral_congr fun y ↦ ?_).trans_lt hfin |>.ne
  rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, dist_zero_left]

private lemma integrable_norm_pow_map_imageBlock {n m k : ℕ} (hm : m ∣ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n × Fin n))}
    (hint : Integrable (fun x ↦ ‖x‖ ^ k) μ) (i : Fin (n / m) × Fin (n / m)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m × Fin m) ↦ ‖w‖ ^ k) (μ.map (imageBlock hm i)) := by
  refine (integrable_map_measure (g := fun w : EuclideanSpace ℝ (Fin m × Fin m) ↦ ‖w‖ ^ k)
    (continuous_norm.pow k).aestronglyMeasurable
    (imageBlock hm i).continuous.aemeasurable).mpr ?_
  refine hint.mono' ((imageBlock hm i).continuous.norm.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_imageBlock_le hm i x) k

private lemma exists_linear_growth_posterior_of_pos_prior {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∃ a > 0, ∃ C, ∀ x, a * ‖x‖ - C ≤ likelihoodPotential lam A y x + tvPriorPotential δ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one,
      -(likelihoodPotential lam A y 0 + tvPriorPotential (n := 0) δ 0), fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0; subst hx; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨δ / n, div_pos hδ hn_pos, 0, fun x ↦ ?_⟩
    have htv : (δ / n) * ‖x‖ ≤ tvPriorPotential δ x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos, tvPriorPotential_def]
      linarith [mul_le_mul_of_nonneg_left (norm_le_mul_discreteTV x) hδ.le]
    linarith [likelihoodPotential_nonneg hlam A y x]

private lemma exists_linear_growth_smoothedPosterior_of_pos_prior {n : ℕ} {lam δ ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∃ a > 0, ∃ C, ∀ x, a * ‖x‖ - C ≤ likelihoodPotential lam A y x + smoothedTVPotential δ ε x := by
  obtain ⟨a, ha, C, hC⟩ := exists_linear_growth_posterior_of_pos_prior hlam hδ A y
  exact ⟨a, ha, C, fun x ↦ (hC x).trans
    (add_le_add_right (tvPriorPotential_le_smoothedTVPotential hδ.le hε x) _)⟩

private lemma exists_linear_growth_of_isBlockDiagDominant {n m : ℕ} {hm : m ∣ n} {lam c : ℝ}
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∃ a > 0, ∃ C, ∀ x, a * ‖x‖ - C ≤ likelihoodPotential lam A y x := by
  have hc : 0 < c := (isBlockDiagDominant_iff hm c (Aᵀ * A)).mp hC |>.1
  have ha : 0 < lam * c / 4 := by positivity
  refine ⟨lam * c / 4, ha, lam * c / 4 + (lam / 2) * ‖y‖ ^ 2, fun x ↦ ?_⟩
  have hsq : ‖x‖ - 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hsq ha.le, likelihoodPotential_ge_norm_sq hlam.le hC y x]

private lemma isProbabilityMeasure_map_imageBlock {n m : ℕ} (hm : m ∣ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n × Fin n))} [IsProbabilityMeasure μ]
    (i : Fin (n / m) × Fin (n / m)) : IsProbabilityMeasure (μ.map (imageBlock hm i)) :=
  ⟨by rw [Measure.map_apply (imageBlock hm i).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Strict positivity of the posterior normalizing constant. -/
theorem lintegral_posteriorDensity_pos {n : ℕ} (lam δ : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    0 < ∫⁻ x, posteriorDensity lam δ A y x ∂volume := by
  rw [posteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_pos
    ((continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ))

/-- Strict positivity of the smoothed posterior normalizing constant. -/
theorem lintegral_smoothedPosteriorDensity_pos {n : ℕ} (lam δ ε : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    0 < ∫⁻ x, smoothedPosteriorDensity lam δ ε A y x ∂volume := by
  rw [smoothedPosteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_pos
    ((continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε))

section PosPriorRegime
variable {n m : ℕ}

/-- Finiteness of `∫⁻ x, posteriorDensity lam δ A y x ∂volume` when `0 ≤ lam` and `0 < δ`. -/
theorem lintegral_posteriorDensity_ne_top_of_pos_prior {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∫⁻ x, posteriorDensity lam δ A y x ∂volume ≠ ⊤ := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_posterior_of_pos_prior hlam hδ A y
  rw [posteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_ne_top_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ)) ha hcoerc

/-- Finiteness of `∫⁻ x, smoothedPosteriorDensity lam δ ε A y x ∂volume` when `0 ≤ lam`, `0 < δ`,
and `0 ≤ ε`. -/
theorem lintegral_smoothedPosteriorDensity_ne_top_of_pos_prior {lam δ ε : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∫⁻ x, smoothedPosteriorDensity lam δ ε A y x ∂volume ≠ ⊤ := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_smoothedPosterior_of_pos_prior hlam hδ hε A y
  rw [smoothedPosteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_ne_top_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε)) ha hcoerc

/-- `posteriorMeasure lam δ A y` is a probability measure when `0 ≤ lam` and `0 < δ`. -/
theorem isProbabilityMeasure_posteriorMeasure_of_pos_prior {lam δ : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) : IsProbabilityMeasure (posteriorMeasure lam δ A y) :=
  isProbabilityMeasure_normalizedDensityMeasure (lintegral_posteriorDensity_pos lam δ A y)
    (lintegral_posteriorDensity_ne_top_of_pos_prior hlam hδ A y)

/-- `smoothedPosteriorMeasure lam δ ε A y` is a probability measure when `0 ≤ lam`, `0 < δ`, and
`0 ≤ ε`. -/
theorem isProbabilityMeasure_smoothedPosteriorMeasure_of_pos_prior {lam δ ε : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    IsProbabilityMeasure (smoothedPosteriorMeasure lam δ ε A y) :=
  isProbabilityMeasure_normalizedDensityMeasure (lintegral_smoothedPosteriorDensity_pos lam δ ε A y)
    (lintegral_smoothedPosteriorDensity_ne_top_of_pos_prior hlam hδ hε A y)

/-- Polynomial moment integrability for `posteriorMeasure` when `0 ≤ lam` and `0 < δ`. -/
theorem integrable_norm_pow_posteriorMeasure_of_pos_prior {lam δ : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k) (posteriorMeasure lam δ A y) := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_posterior_of_pos_prior hlam hδ A y
  rw [posteriorMeasure_def, posteriorDensity_eq_exp_neg]
  exact integrable_norm_pow_normalizedBoltzmann_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ)) ha hcoerc k

/-- Polynomial moment integrability for `smoothedPosteriorMeasure` when `0 ≤ lam`, `0 < δ`, and
`0 ≤ ε`. -/
theorem integrable_norm_pow_smoothedPosteriorMeasure_of_pos_prior {lam δ ε : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k) (smoothedPosteriorMeasure lam δ ε A y) := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_smoothedPosterior_of_pos_prior hlam hδ hε A y
  rw [smoothedPosteriorMeasure_def, smoothedPosteriorDensity_eq_exp_neg]
  exact integrable_norm_pow_normalizedBoltzmann_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε)) ha hcoerc k

/-- Finite first Wasserstein moment for `posteriorMeasure` when `0 ≤ lam` and `0 < δ`. -/
theorem hasFiniteMoment_one_posteriorMeasure_of_pos_prior {lam δ : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) : HasFiniteMoment 1 (posteriorMeasure lam δ A y) := by
  have := isProbabilityMeasure_posteriorMeasure_of_pos_prior hlam hδ A y
  exact hasFiniteMoment_one_of_integrable_norm
    (by simpa using integrable_norm_pow_posteriorMeasure_of_pos_prior hlam hδ A y 1)

/-- Finite first Wasserstein moment for `smoothedPosteriorMeasure` when `0 ≤ lam`, `0 < δ`, and
`0 ≤ ε`. -/
theorem hasFiniteMoment_one_smoothedPosteriorMeasure_of_pos_prior {lam δ ε : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasFiniteMoment 1 (smoothedPosteriorMeasure lam δ ε A y) := by
  have := isProbabilityMeasure_smoothedPosteriorMeasure_of_pos_prior hlam hδ hε A y
  exact hasFiniteMoment_one_of_integrable_norm
    (by simpa using integrable_norm_pow_smoothedPosteriorMeasure_of_pos_prior hlam hδ hε A y 1)

/-- `posteriorBlockMarginal` is a probability measure when `0 ≤ lam` and `0 < δ`. -/
theorem isProbabilityMeasure_posteriorBlockMarginal_of_pos_prior (hm : m ∣ n) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    IsProbabilityMeasure (posteriorBlockMarginal hm lam δ A y i) := by
  have := isProbabilityMeasure_posteriorMeasure_of_pos_prior hlam hδ A y
  exact isProbabilityMeasure_map_imageBlock hm i

/-- `smoothedPosteriorBlockMarginal` is a probability measure when `0 ≤ lam`, `0 < δ`, and
`0 ≤ ε`. -/
theorem isProbabilityMeasure_smoothedPosteriorBlockMarginal_of_pos_prior (hm : m ∣ n)
    {lam δ ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n × Fin n))
    (i : Fin (n / m) × Fin (n / m)) :
    IsProbabilityMeasure (smoothedPosteriorBlockMarginal hm lam δ ε A y i) := by
  have := isProbabilityMeasure_smoothedPosteriorMeasure_of_pos_prior hlam hδ hε A y
  exact isProbabilityMeasure_map_imageBlock hm i

/-- Polynomial moment integrability on `posteriorBlockMarginal` when `0 ≤ lam` and `0 < δ`. -/
theorem integrable_norm_pow_posteriorBlockMarginal_of_pos_prior (hm : m ∣ n) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) (k : ℕ) :
    Integrable (fun w ↦ ‖w‖ ^ k) (posteriorBlockMarginal hm lam δ A y i) :=
  integrable_norm_pow_map_imageBlock hm
    (integrable_norm_pow_posteriorMeasure_of_pos_prior hlam hδ A y k) i

/-- Polynomial moment integrability on `smoothedPosteriorBlockMarginal` when `0 ≤ lam`, `0 < δ`,
and `0 ≤ ε`. -/
theorem integrable_norm_pow_smoothedPosteriorBlockMarginal_of_pos_prior (hm : m ∣ n) {lam δ ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) (k : ℕ) :
    Integrable (fun w ↦ ‖w‖ ^ k) (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
  integrable_norm_pow_map_imageBlock hm
    (integrable_norm_pow_smoothedPosteriorMeasure_of_pos_prior hlam hδ hε A y k) i

/-- Finite first Wasserstein moment on `posteriorBlockMarginal` when `0 ≤ lam` and `0 < δ`. -/
theorem hasFiniteMoment_one_posteriorBlockMarginal_of_pos_prior (hm : m ∣ n) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    HasFiniteMoment 1 (posteriorBlockMarginal hm lam δ A y i) :=
  (hasFiniteMoment_one_posteriorMeasure_of_pos_prior hlam hδ A y).map
    (fun _ ↦ measurable_edist_right) (imageBlock hm i).continuous.measurable
    (imageBlock hm i).lipschitzWith

/-- Finite first Wasserstein moment on `smoothedPosteriorBlockMarginal` when `0 ≤ lam`, `0 < δ`,
and `0 ≤ ε`. -/
theorem hasFiniteMoment_one_smoothedPosteriorBlockMarginal_of_pos_prior (hm : m ∣ n) {lam δ ε : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hε : 0 ≤ ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    HasFiniteMoment 1 (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
  (hasFiniteMoment_one_smoothedPosteriorMeasure_of_pos_prior hlam hδ hε A y).map
    (fun _ ↦ measurable_edist_right) (imageBlock hm i).continuous.measurable
    (imageBlock hm i).lipschitzWith

end PosPriorRegime

section BlockDominantRegime
variable {n m : ℕ} {hm : m ∣ n} {lam δ c : ℝ} {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}

/-- Finiteness of `∫⁻ x, posteriorDensity lam δ A y x ∂volume` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem lintegral_posteriorDensity_ne_top_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∫⁻ x, posteriorDensity lam δ A y x ∂volume ≠ ⊤ := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_of_isBlockDiagDominant hlam hC y
  rw [posteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_ne_top_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ)) ha
    fun x ↦ (hcoerc x).trans (le_add_of_nonneg_right (tvPriorPotential_nonneg hδ x))

/-- Finiteness of `∫⁻ x, smoothedPosteriorDensity lam δ ε A y x ∂volume` under `0 < lam`, `0 ≤ δ`,
and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem lintegral_smoothedPosteriorDensity_ne_top_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∫⁻ x, smoothedPosteriorDensity lam δ ε A y x ∂volume ≠ ⊤ := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_of_isBlockDiagDominant hlam hC y
  rw [smoothedPosteriorDensity_eq_exp_neg]
  exact lintegral_boltzmann_ne_top_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε)) ha
    fun x ↦ (hcoerc x).trans (le_add_of_nonneg_right (smoothedTVPotential_nonneg hδ ε x))

/-- `posteriorMeasure lam δ A y` is a probability measure under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem isProbabilityMeasure_posteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    IsProbabilityMeasure (posteriorMeasure lam δ A y) :=
  isProbabilityMeasure_normalizedDensityMeasure (lintegral_posteriorDensity_pos lam δ A y)
    (lintegral_posteriorDensity_ne_top_of_isBlockDiagDominant hlam hC hδ y)

/-- `smoothedPosteriorMeasure lam δ ε A y` is a probability measure under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem isProbabilityMeasure_smoothedPosteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    IsProbabilityMeasure (smoothedPosteriorMeasure lam δ ε A y) :=
  isProbabilityMeasure_normalizedDensityMeasure (lintegral_smoothedPosteriorDensity_pos lam δ ε A y)
    (lintegral_smoothedPosteriorDensity_ne_top_of_isBlockDiagDominant hlam hC hδ ε y)

/-- Polynomial moment integrability for `posteriorMeasure` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem integrable_norm_pow_posteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k) (posteriorMeasure lam δ A y) := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_of_isBlockDiagDominant hlam hC y
  rw [posteriorMeasure_def, posteriorDensity_eq_exp_neg]
  exact integrable_norm_pow_normalizedBoltzmann_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_tvPriorPotential δ)) ha
    (fun x ↦ (hcoerc x).trans (le_add_of_nonneg_right (tvPriorPotential_nonneg hδ x))) k

/-- Polynomial moment integrability for `smoothedPosteriorMeasure` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem integrable_norm_pow_smoothedPosteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k) (smoothedPosteriorMeasure lam δ ε A y) := by
  obtain ⟨a, ha, C, hcoerc⟩ := exists_linear_growth_of_isBlockDiagDominant hlam hC y
  rw [smoothedPosteriorMeasure_def, smoothedPosteriorDensity_eq_exp_neg]
  exact integrable_norm_pow_normalizedBoltzmann_of_linear_growth
    ((continuous_likelihoodPotential lam A y).add (continuous_smoothedTVPotential δ ε)) ha
    (fun x ↦ (hcoerc x).trans (le_add_of_nonneg_right (smoothedTVPotential_nonneg hδ ε x))) k

/-- Finite first Wasserstein moment for `posteriorMeasure` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem hasFiniteMoment_one_posteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasFiniteMoment 1 (posteriorMeasure lam δ A y) := by
  have := isProbabilityMeasure_posteriorMeasure_of_isBlockDiagDominant hlam hC hδ y
  exact hasFiniteMoment_one_of_integrable_norm
    (by simpa using integrable_norm_pow_posteriorMeasure_of_isBlockDiagDominant hlam hC hδ y 1)

/-- Finite first Wasserstein moment for `smoothedPosteriorMeasure` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem hasFiniteMoment_one_smoothedPosteriorMeasure_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasFiniteMoment 1 (smoothedPosteriorMeasure lam δ ε A y) := by
  have := isProbabilityMeasure_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hC hδ ε y
  exact hasFiniteMoment_one_of_integrable_norm
    (by simpa using
      integrable_norm_pow_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hC hδ ε y 1)

/-- `posteriorBlockMarginal` is a probability measure under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem isProbabilityMeasure_posteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    IsProbabilityMeasure (posteriorBlockMarginal hm lam δ A y i) := by
  have := isProbabilityMeasure_posteriorMeasure_of_isBlockDiagDominant hlam hC hδ y
  exact isProbabilityMeasure_map_imageBlock hm i

/-- `smoothedPosteriorBlockMarginal` is a probability measure under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem isProbabilityMeasure_smoothedPosteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    IsProbabilityMeasure (smoothedPosteriorBlockMarginal hm lam δ ε A y i) := by
  have := isProbabilityMeasure_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hC hδ ε y
  exact isProbabilityMeasure_map_imageBlock hm i

/-- Polynomial moment integrability on `posteriorBlockMarginal` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem integrable_norm_pow_posteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) (k : ℕ) :
    Integrable (fun w ↦ ‖w‖ ^ k) (posteriorBlockMarginal hm lam δ A y i) :=
  integrable_norm_pow_map_imageBlock hm
    (integrable_norm_pow_posteriorMeasure_of_isBlockDiagDominant hlam hC hδ y k) i

/-- Polynomial moment integrability on `smoothedPosteriorBlockMarginal` under `0 < lam`, `0 ≤ δ`,
and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem integrable_norm_pow_smoothedPosteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) (k : ℕ) :
    Integrable (fun w ↦ ‖w‖ ^ k) (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
  integrable_norm_pow_map_imageBlock hm
    (integrable_norm_pow_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hC hδ ε y k) i

/-- Finite first Wasserstein moment on `posteriorBlockMarginal` under `0 < lam`, `0 ≤ δ`, and
`IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem hasFiniteMoment_one_posteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    HasFiniteMoment 1 (posteriorBlockMarginal hm lam δ A y i) :=
  (hasFiniteMoment_one_posteriorMeasure_of_isBlockDiagDominant hlam hC hδ y).map
    (fun _ ↦ measurable_edist_right) (imageBlock hm i).continuous.measurable
    (imageBlock hm i).lipschitzWith

/-- Finite first Wasserstein moment on `smoothedPosteriorBlockMarginal` under `0 < lam`, `0 ≤ δ`,
and `IsBlockDiagDominant hm c (Aᵀ * A)`. -/
theorem hasFiniteMoment_one_smoothedPosteriorBlockMarginal_of_isBlockDiagDominant (hlam : 0 < lam)
    (hC : IsBlockDiagDominant hm c (Aᵀ * A)) (hδ : 0 ≤ δ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin (n / m) × Fin (n / m)) :
    HasFiniteMoment 1 (smoothedPosteriorBlockMarginal hm lam δ ε A y i) :=
  (hasFiniteMoment_one_smoothedPosteriorMeasure_of_isBlockDiagDominant hlam hC hδ ε y).map
    (fun _ ↦ measurable_edist_right) (imageBlock hm i).continuous.measurable
    (imageBlock hm i).lipschitzWith

end BlockDominantRegime

end PosteriorsAndMoments

end Papers.arxiv_2409_09810

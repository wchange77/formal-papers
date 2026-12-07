module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo,
Antti Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville
Kolehmainen, "Sparse Dictionary-Based Solution of Dynamic Inverse Problems",
arXiv:2602.18593 (v1, 2026-02-20), https://arxiv.org/abs/2602.18593v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2602_18593.HierarchicalPriors

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gamma

/-!
# Sparsity-Promoting Hierarchical Bayesian Model and Joint Strict Convexity

This module formalizes the joint posterior factorization, normalized Bayes posterior densities,
Gibbs energy functional, joint strict convexity, sublevel compactness, and variational Maximum A
Posteriori (MAP) theory for linear dictionary-based inverse problems in Lean with standard axioms,
building on the conditionally Gaussian priors and Gamma hyperpriors in
`Papers.arxiv_2602_18593.HierarchicalPriors`.

Given an observation vector `b : M → ℂ` and forward-dictionary operator `A : Matrix M P ℂ`
(representing the whitened composite forward-dictionary matrix `F * W`), the unknown dictionary
coefficient vector `z` is endowed with a zero-mean conditionally Gaussian prior with diagonal
variance vector `θ : P → ℝ`, while the positive variance parameters `θ i` follow independent
identically distributed Gamma hyperpriors of shape `β > 0` and scale `ϑ > 0`. Summarizing the
joint posterior by its MAP estimate reduces to minimizing the IAS Gibbs energy functional on the
open positive variance orthant `iasPosDomain P`, which we prove is jointly strictly convex (with
no rank assumption on `A`), has compact sublevel sets for `0 < ϑ` and `0 < η`, and admits a
unique global MAP minimizer.

## Main declarations

* Joint posterior densities, Gibbs energy, and Gibbs posterior bridge: `iasPosDomain`,
  `iasGibbsEnergy`, `exp_neg_iasGibbsEnergy_real`, `exp_neg_iasGibbsEnergy_complex`,
  `iasComplexUnnormPosterior`, `iasRealUnnormPosterior`, `iasComplexPosteriorPDF`,
  `iasRealPosteriorPDF`, `integrable_iasComplexUnnormPosterior`,
  `integrable_iasRealUnnormPosterior`, `integral_iasComplexUnnormPosterior_pos`,
  `integral_iasRealUnnormPosterior_pos`, `integral_iasComplexUnnormPosterior_le_one`,
  `integral_iasRealUnnormPosterior_le_one`, `integral_iasComplexPosteriorPDF`,
  `integral_iasRealPosteriorPDF`, `iasComplexPosteriorPDF_eq_gibbsDensity`,
  `isProbabilityMeasure_iasComplexPosterior`, `isMaxOn_posterior_iff_isMinOn_iasGibbsEnergy`.
* Strict convexity, sublevel compactness, and unique MAP characterization:
  `perspective_norm_sq_sub`, `strictConvexOn_iasGibbsEnergy`, `isCompact_iasSublevel`,
  `existsUnique_iasMAP`, `iasMAP`, `iasMAP_zero`,
  `isMaxOn_iasComplexPosteriorPDF_iff_eq_iasMAP`,
  `isMaxOn_iasRealPosteriorPDF_iff_isMinOn_iasGibbsEnergy`,
  `isMaxOn_iasRealPosteriorPDF_iff_eq_iasMAP`.

## Source correspondence

* Section `sec:problemDefinition`, equation `eq:Likelihood`: whitened Gaussian likelihood factor
  `exp (-(1 / 2) * ‖b - A *ᵥ z‖₂²)`.
* Section `sec:SPHB`, equations `eqn:Gibbs` and `eqn:MAP`, and Section 1 (joint strict convexity
  and unique MAP solution): `iasGibbsEnergy`, `exp_neg_iasGibbsEnergy_real`,
  `exp_neg_iasGibbsEnergy_complex`, `iasComplexPosteriorPDF`, `iasRealPosteriorPDF`,
  `iasComplexPosteriorPDF_eq_gibbsDensity`, `isProbabilityMeasure_iasComplexPosterior`,
  `isMaxOn_posterior_iff_isMinOn_iasGibbsEnergy`, `isMaxOn_iasComplexPosteriorPDF_iff_eq_iasMAP`,
  `isMaxOn_iasRealPosteriorPDF_iff_eq_iasMAP`, `strictConvexOn_iasGibbsEnergy`,
  `isCompact_iasSublevel`, `existsUnique_iasMAP`, `iasMAP`, `iasMAP_zero`.

## Formalization notes

* **Real vs. complex conditionally Gaussian determinant prefactor (`eq:CondGauss`, `eqn:Gibbs`)**:
  In Section `sec:SPHB`, `eq:CondGauss` writes the prefactor `∏ i, θ_i^{-1/2}` (contributing
  `-(1 / 2) * ∑ i, log θ_i`) alongside the complex numerator `Re(z_i)² + Im(z_i)²`. For real
  coefficients `z : P → ℝ`, the normalized 1D Gaussian product has prefactor
  `∏ i, (2π θ_i)^{-1/2}` and combines with the `Gamma(β, ϑ)` hyperprior to yield the log-variance
  coefficient `3 / 2 - β` in `eqn:Gibbs` (`η = β - 3 / 2` in `exp_neg_iasGibbsEnergy_real`). For
  circularly symmetric complex coefficients `z : P → ℂ` with independent `N(0, θ_i)` real and
  imaginary parts, the normalized 2D Gaussian product has prefactor `∏ i, (2π θ_i)⁻¹`
  (contributing `-∑ i, log θ_i`) and combines with `Gamma(β, ϑ)` to yield log-variance coefficient
  `2 - β` (`η = β - 2` in `exp_neg_iasGibbsEnergy_complex`). Both cases unify in the parameterized
  functional `iasGibbsEnergy b A ϑ η`.
* **Sign convention for `η` (`eqn:Gibbs` vs. Section 5.3)**: Section 5.2 introduces the
  shorthand `η = 3 / 2 - β` with `+η ln θ_i` in the objective display while differentiating it
  as `1 / ϑ - η θ_i⁻¹ - z_i² / (2 θ_i²) = 0`, whereas Section 5.3 defines `η = β - 3 / 2 > 0`.
  We adopt the Section 5.3 convention `η > 0` with penalty `θ_i / ϑ - η * log θ_i`, under which
  `3 / 2 - β = -η` for `β = 3 / 2 + η`, the stationary equation and closed-form update have the
  stated signs, and `iasGibbsEnergy` is jointly strictly convex and coercive on `iasPosDomain P`.
-/

public section

namespace Papers.arxiv_2602_18593

open MeasureTheory Filter ProbabilityTheory
open scoped Topology Matrix

private lemma complex_re_sq_add_im_sq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-! ### 3. Joint Posterior Factorization, IAS Gibbs Energy, and MAP Equivalence -/

section PosDomain

/-- Feasible positive-variance domain `{p | ∀ i, 0 < p.2 i}` in `(P → ℂ) × (P → ℝ)`. -/
@[expose]
def iasPosDomain (P : Type*) : Set ((P → ℂ) × (P → ℝ)) := {p | ∀ i, 0 < p.2 i}

/-- Unfolding equation for `iasPosDomain`. -/
theorem iasPosDomain_def (P : Type*) : iasPosDomain P = {p | ∀ i, 0 < p.2 i} := rfl

@[simp, grind =]
theorem mem_iasPosDomain {P : Type*} {p : (P → ℂ) × (P → ℝ)} :
    p ∈ iasPosDomain P ↔ ∀ i, 0 < p.2 i := Iff.rfl

/-- The positive variance orthant `iasPosDomain P` is nonempty (witnessed by `(0, fun _ ↦ 1)`). -/
theorem iasPosDomain_nonempty (P : Type*) : (iasPosDomain P).Nonempty :=
  ⟨(0, fun _ ↦ 1), fun _ ↦ one_pos⟩

/-- The positive variance orthant `iasPosDomain P` is convex over `ℝ`. -/
theorem convex_iasPosDomain (P : Type*) : Convex ℝ (iasPosDomain P) := by
  intro p hp q hq a b ha hb hab i
  change 0 < a * p.2 i + b * q.2 i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by simpa only [zero_add] using hab
    subst hb1; simpa only [zero_mul, one_mul, zero_add] using hq i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp i)) (mul_nonneg hb (hq i).le)

/-- For finite `P`, `iasPosDomain P` is an open subset of `(P → ℂ) × (P → ℝ)`. -/
theorem isOpen_iasPosDomain {P : Type*} [Finite P] : IsOpen (iasPosDomain P) := by
  have heq : iasPosDomain P = ⋂ i : P, {p : (P → ℂ) × (P → ℝ) | 0 < p.2 i} := by
    ext p; simp only [iasPosDomain_def, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)

private lemma isOpen_posOrthant (P α : Type*) [Finite P] [TopologicalSpace α] :
    IsOpen {p : (P → α) × (P → ℝ) | ∀ i, 0 < p.2 i} := by
  have heq : {p : (P → α) × (P → ℝ) | ∀ i, 0 < p.2 i} =
      ⋂ i : P, {p : (P → α) × (P → ℝ) | 0 < p.2 i} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)

end PosDomain

section GibbsAndMAP

variable {M P : Type*} [Fintype M] [Fintype P]

/-- Joint IAS Gibbs energy functional for observation `b : M → ℂ`, forward dictionary
`A : Matrix M P ℂ`, Gamma scale `ϑ`, and sparsity parameter `η`. -/
@[expose]
noncomputable def iasGibbsEnergy
    (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (z : P → ℂ) (θ : P → ℝ) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
    (1 / 2) * (∑ i : P, ‖z i‖ ^ 2 / θ i) +
    ∑ i : P, (θ i / ϑ - η * Real.log (θ i))

/-- Unfolding equation for `iasGibbsEnergy`. -/
theorem iasGibbsEnergy_def (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (z : P → ℂ) (θ : P → ℝ) :
    iasGibbsEnergy b A ϑ η z θ =
      (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
        (1 / 2) * (∑ i : P, ‖z i‖ ^ 2 / θ i) +
        ∑ i : P, (θ i / ϑ - η * Real.log (θ i)) := rfl

/-- Coordinatewise sum expansion of `iasGibbsEnergy`. -/
theorem iasGibbsEnergy_eq_sum (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (z : P → ℂ) (θ : P → ℝ) :
    iasGibbsEnergy b A ϑ η z θ =
      (1 / 2) * (∑ m : M, ‖(b - A *ᵥ z) m‖ ^ 2) +
        (1 / 2) * (∑ i : P, ‖z i‖ ^ 2 / θ i) +
        ∑ i : P, (θ i / ϑ - η * Real.log (θ i)) := by
  rw [iasGibbsEnergy_def, PiLp.norm_sq_eq_of_L2]

/-- Matrix-vector `ℓ₂` representation of `iasGibbsEnergy` on `∀ i, 0 < θ i`. -/
theorem iasGibbsEnergy_eq_norm_diagonal [DecidableEq P]
    (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasGibbsEnergy b A ϑ η z θ =
      (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2 +
        (1 / 2) * ‖WithLp.toLp 2 (Matrix.diagonal (fun i ↦ ((Real.sqrt (θ i))⁻¹ : ℂ)) *ᵥ z)‖ ^ 2 +
        ∑ i : P, (θ i / ϑ - η * Real.log (θ i)) := by
  rw [iasGibbsEnergy_def, sum_norm_sq_div_eq_norm_diagonal_mulVec hθ]

/-- Exact Bayes joint posterior factorization for real dictionary coefficients `z : P → ℝ`. -/
theorem exp_neg_iasGibbsEnergy_real (b : M → ℂ) (A : Matrix M P ℂ)
    {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (z : P → ℝ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (z i : ℂ))‖ ^ 2) *
        iasRealCondGaussianPDF θ z * iasGammaHyperpriorPDF β ϑ θ =
      ((2 * Real.pi) ^ (-(Fintype.card P : ℝ) / 2) *
          (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))) *
        Real.exp (-iasGibbsEnergy b A ϑ (β - 3 / 2) (fun i ↦ (z i : ℂ)) θ) := by
  rw [iasRealCondGaussianPDF_eq_exp hθ, iasGammaHyperpriorPDF_eq_exp hβ hϑ hθ]
  have hnorm : ∑ i : P, ‖(z i : ℂ)‖ ^ 2 / θ i = ∑ i : P, (z i) ^ 2 / θ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hexp : Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (z i : ℂ))‖ ^ 2) *
      Real.exp (-(1 / 2) * (∑ i, (z i) ^ 2 / θ i) - (1 / 2) * ∑ i, Real.log (θ i)) *
      Real.exp (-∑ i : P, (θ i / ϑ + (1 - β) * Real.log (θ i))) =
      Real.exp (-iasGibbsEnergy b A ϑ (β - 3 / 2) (fun i ↦ (z i : ℂ)) θ) := by
    rw [← Real.exp_add, ← Real.exp_add, iasGibbsEnergy_def, hnorm]
    congr 1
    have hsum : -(1 / 2) * (∑ i : P, Real.log (θ i)) -
        ∑ i : P, (θ i / ϑ + (1 - β) * Real.log (θ i)) =
        -∑ i : P, (θ i / ϑ - (β - 3 / 2) * Real.log (θ i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  linear_combination ((2 * Real.pi) ^ (-(Fintype.card P : ℝ) / 2) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))) * hexp

/-- Exact Bayes joint posterior factorization for complex dictionary coefficients `z : P → ℂ`. -/
theorem exp_neg_iasGibbsEnergy_complex (b : M → ℂ) (A : Matrix M P ℂ)
    {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2) *
        iasComplexCondGaussianPDF θ z * iasGammaHyperpriorPDF β ϑ θ =
      ((2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
          (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))) *
        Real.exp (-iasGibbsEnergy b A ϑ (β - 2) z θ) := by
  rw [iasComplexCondGaussianPDF_eq_exp hθ, iasGammaHyperpriorPDF_eq_exp hβ hϑ hθ]
  have hexp : Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z)‖ ^ 2) *
      Real.exp (-(1 / 2) * (∑ i, ‖z i‖ ^ 2 / θ i) - ∑ i, Real.log (θ i)) *
      Real.exp (-∑ i : P, (θ i / ϑ + (1 - β) * Real.log (θ i))) =
      Real.exp (-iasGibbsEnergy b A ϑ (β - 2) z θ) := by
    rw [← Real.exp_add, ← Real.exp_add, iasGibbsEnergy_def]
    congr 1
    have hsum : -(∑ i : P, Real.log (θ i)) - ∑ i : P, (θ i / ϑ + (1 - β) * Real.log (θ i)) =
        -∑ i : P, (θ i / ϑ - (β - 2) * Real.log (θ i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  linear_combination ((2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))) * hexp

/-- Variational equivalence of MAP estimation for unnormalized posteriors with `C > 0`. -/
theorem isMaxOn_posterior_iff_isMinOn_iasGibbsEnergy
    (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) {C : ℝ} (hC : 0 < C)
    (pStar : (P → ℂ) × (P → ℝ)) :
    IsMaxOn (fun p : (P → ℂ) × (P → ℝ) ↦ C * Real.exp (-iasGibbsEnergy b A ϑ η p.1 p.2))
        (iasPosDomain P) pStar ↔
      IsMinOn (fun p : (P → ℂ) × (P → ℝ) ↦ iasGibbsEnergy b A ϑ η p.1 p.2)
        (iasPosDomain P) pStar := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Unnormalized joint posterior density on `(P → ℂ) × (P → ℝ)` given observation `b : M → ℂ` and
forward dictionary `A : Matrix M P ℂ`. -/
@[expose]
noncomputable def iasComplexUnnormPosterior
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℂ) × (P → ℝ)) : ℝ :=
  Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2) *
    iasComplexCondGaussianPDF p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2

/-- Unfolding equation for `iasComplexUnnormPosterior`. -/
theorem iasComplexUnnormPosterior_def
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℂ) × (P → ℝ)) :
    iasComplexUnnormPosterior b A β ϑ p =
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2) *
        iasComplexCondGaussianPDF p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 := rfl

/-- Unnormalized joint posterior density on `(P → ℝ) × (P → ℝ)` for real dictionary coefficients
lifted into `P → ℂ`. -/
@[expose]
noncomputable def iasRealUnnormPosterior
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℝ) × (P → ℝ)) : ℝ :=
  Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (p.1 i : ℂ))‖ ^ 2) *
    iasRealCondGaussianPDF p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2

/-- Unfolding equation for `iasRealUnnormPosterior`. -/
theorem iasRealUnnormPosterior_def
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℝ) × (P → ℝ)) :
    iasRealUnnormPosterior b A β ϑ p =
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (p.1 i : ℂ))‖ ^ 2) *
        iasRealCondGaussianPDF p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 := rfl

/-- Normalized joint Bayes posterior density on `(P → ℂ) × (P → ℝ)`. -/
@[expose]
noncomputable def iasComplexPosteriorPDF
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℂ) × (P → ℝ)) : ℝ :=
  iasComplexUnnormPosterior b A β ϑ p / ∫ q, iasComplexUnnormPosterior b A β ϑ q

/-- Unfolding equation for `iasComplexPosteriorPDF`. -/
theorem iasComplexPosteriorPDF_def
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℂ) × (P → ℝ)) :
    iasComplexPosteriorPDF b A β ϑ p =
      iasComplexUnnormPosterior b A β ϑ p / ∫ q, iasComplexUnnormPosterior b A β ϑ q := rfl

/-- Normalized joint Bayes posterior density on `(P → ℝ) × (P → ℝ)`. -/
@[expose]
noncomputable def iasRealPosteriorPDF
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℝ) × (P → ℝ)) : ℝ :=
  iasRealUnnormPosterior b A β ϑ p / ∫ q, iasRealUnnormPosterior b A β ϑ q

/-- Unfolding equation for `iasRealPosteriorPDF`. -/
theorem iasRealPosteriorPDF_def
    (b : M → ℂ) (A : Matrix M P ℂ) (β ϑ : ℝ) (p : (P → ℝ) × (P → ℝ)) :
    iasRealPosteriorPDF b A β ϑ p =
      iasRealUnnormPosterior b A β ϑ p / ∫ q, iasRealUnnormPosterior b A β ϑ q := rfl

/-- Nonnegativity of `iasComplexUnnormPosterior` for `0 < β` and `0 < ϑ`. -/
theorem iasComplexUnnormPosterior_nonneg
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    (p : (P → ℂ) × (P → ℝ)) : 0 ≤ iasComplexUnnormPosterior b A β ϑ p :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (iasComplexCondGaussianPDF_nonneg p.2 p.1))
    (iasGammaHyperpriorPDF_nonneg hβ hϑ p.2)

/-- Strict positivity of `iasComplexUnnormPosterior` on `iasPosDomain P` for `0 < β` and
`0 < ϑ`. -/
theorem iasComplexUnnormPosterior_pos
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    {p : (P → ℂ) × (P → ℝ)} (hp : p ∈ iasPosDomain P) :
    0 < iasComplexUnnormPosterior b A β ϑ p :=
  mul_pos (mul_pos (Real.exp_pos _) (iasComplexCondGaussianPDF_pos hp p.1))
    (iasGammaHyperpriorPDF_pos hβ hϑ hp)

/-- Nonnegativity of `iasRealUnnormPosterior` for `0 < β` and `0 < ϑ`. -/
theorem iasRealUnnormPosterior_nonneg
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    (p : (P → ℝ) × (P → ℝ)) : 0 ≤ iasRealUnnormPosterior b A β ϑ p :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (iasRealCondGaussianPDF_nonneg p.2 p.1))
    (iasGammaHyperpriorPDF_nonneg hβ hϑ p.2)

/-- Strict positivity of `iasRealUnnormPosterior` on `{p | ∀ i, 0 < p.2 i}` for `0 < β` and
`0 < ϑ`. -/
theorem iasRealUnnormPosterior_pos
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    {p : (P → ℝ) × (P → ℝ)} (hp : ∀ i, 0 < p.2 i) :
    0 < iasRealUnnormPosterior b A β ϑ p :=
  mul_pos (mul_pos (Real.exp_pos _) (iasRealCondGaussianPDF_pos hp p.1))
    (iasGammaHyperpriorPDF_pos hβ hϑ hp)

private lemma measurable_iasGammaHyperpriorPDF (β ϑ : ℝ) :
    Measurable (iasGammaHyperpriorPDF (P := P) β ϑ) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_gammaPDFReal β ϑ⁻¹).comp (measurable_pi_apply i)

private lemma measurable_iasComplexCondGaussianProd :
    Measurable (fun p : (P → ℂ) × (P → ℝ) ↦ iasComplexCondGaussianPDF p.2 p.1) := by
  have hmeas : Measurable (fun p : (P → ℂ) × (P → ℝ) ↦ if ∀ i, 0 < p.2 i then
      ∏ i : P, (2 * Real.pi * p.2 i)⁻¹ *
        Real.exp (-((p.1 i).re ^ 2 + (p.1 i).im ^ 2) / (2 * p.2 i)) else 0) := by
    refine Measurable.ite (isOpen_posOrthant P ℂ).measurableSet
      (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) measurable_const
    have hz : Measurable (fun p : (P → ℂ) × (P → ℝ) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hθ : Measurable (fun p : (P → ℂ) × (P → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((measurable_const.mul hθ).inv).mul
      ((((Complex.measurable_re.comp hz).pow_const 2).add
        ((Complex.measurable_im.comp hz).pow_const 2)).neg.div (measurable_const.mul hθ)).exp
  simpa only [iasComplexCondGaussianPDF_def] using hmeas

private lemma measurable_iasRealCondGaussianProd :
    Measurable (fun p : (P → ℝ) × (P → ℝ) ↦ iasRealCondGaussianPDF p.2 p.1) := by
  have hmeas : Measurable (fun p : (P → ℝ) × (P → ℝ) ↦ if ∀ i, 0 < p.2 i then
      ∏ i : P, (2 * Real.pi * p.2 i) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(p.1 i) ^ 2 / (2 * p.2 i)) else 0) := by
    refine Measurable.ite (isOpen_posOrthant P ℝ).measurableSet
      (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) measurable_const
    have hz : Measurable (fun p : (P → ℝ) × (P → ℝ) ↦ p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hθ : Measurable (fun p : (P → ℝ) × (P → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((measurable_const.mul hθ).pow_const _).mul
      (((hz.pow_const 2).neg.div (measurable_const.mul hθ)).exp)
  simpa only [iasRealCondGaussianPDF_def] using hmeas

private lemma unnormPosterior_integrable_and_le_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {K : (P → ℝ) → α → ℝ} {L : α × (P → ℝ) → ℝ}
    (hK_meas : Measurable (fun p : α × (P → ℝ) ↦ K p.2 p.1))
    (hK_nn : ∀ θ z, 0 ≤ K θ z) (hK_zero : ∀ θ z, (¬∀ i, 0 < θ i) → K θ z = 0)
    (hK_int : ∀ θ, (∀ i, 0 < θ i) → Integrable (K θ) μ)
    (hK_one : ∀ θ, (∀ i, 0 < θ i) → ∫ z, K θ z ∂μ = 1)
    (hL_meas : Measurable L) (hL_nn : ∀ p, 0 ≤ L p) (hL_le : ∀ p, L p ≤ 1)
    {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (fun p : α × (P → ℝ) ↦ L p * K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2)
        (μ.prod volume) ∧
      ∫ p : α × (P → ℝ), L p * K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 ∂(μ.prod volume) ≤ 1 := by
  have hmeas_swap : Measurable (fun q : (P → ℝ) × α ↦ K q.1 q.2 * iasGammaHyperpriorPDF β ϑ q.1) :=
    (hK_meas.comp measurable_swap).mul ((measurable_iasGammaHyperpriorPDF β ϑ).comp measurable_fst)
  have hslice_le : ∀ θ : P → ℝ,
      (∫ z : α, K θ z * iasGammaHyperpriorPDF β ϑ θ ∂μ) ≤ iasGammaHyperpriorPDF β ϑ θ := by
    intro θ; rw [integral_mul_const]
    by_cases hθ : ∀ i, 0 < θ i
    · rw [hK_one θ hθ, one_mul]
    · rw [show K θ = fun _ ↦ 0 from funext fun z ↦ hK_zero θ z hθ, integral_zero, zero_mul]
      exact iasGammaHyperpriorPDF_nonneg hβ hϑ θ
  have hswap_int : Integrable (fun q : (P → ℝ) × α ↦
      K q.1 q.2 * iasGammaHyperpriorPDF β ϑ q.1) (volume.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hmeas_swap.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun θ ↦ ?_, ?_⟩
    · dsimp only; by_cases hθ : ∀ i, 0 < θ i
      · exact (hK_int θ hθ).mul_const _
      · rw [show (fun z : α ↦ K θ z * iasGammaHyperpriorPDF β ϑ θ) = 0 from
          funext fun z ↦ by simp only [hK_zero θ z hθ, zero_mul, Pi.zero_apply]]
        exact integrable_zero _ _ _
    · refine (integrable_iasGammaHyperpriorPDF hβ hϑ).mono'
        hmeas_swap.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun θ ↦ ?_)
      have hnn : ∀ z : α, 0 ≤ K θ z * iasGammaHyperpriorPDF β ϑ θ := fun z ↦
        mul_nonneg (hK_nn θ z) (iasGammaHyperpriorPDF_nonneg hβ hϑ θ)
      dsimp only; simp_rw [Real.norm_of_nonneg (hnn _)]
      rw [Real.norm_of_nonneg (integral_nonneg hnn)]; exact hslice_le θ
  have hprior_int : Integrable (fun p : α × (P → ℝ) ↦
      K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2) (μ.prod volume) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := volume).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hswap_int
  have hprior_le : ∫ p : α × (P → ℝ),
      K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 ∂(μ.prod volume) ≤ 1 := by
    rw [MeasureTheory.integral_prod_symm _ hprior_int,
      ← integral_iasGammaHyperpriorPDF (P := P) hβ hϑ]
    exact integral_mono hswap_int.integral_prod_left
      (integrable_iasGammaHyperpriorPDF hβ hϑ) hslice_le
  have hdom : ∀ p : α × (P → ℝ), L p * K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 ≤
      K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2 := fun p ↦ by
    rw [mul_assoc]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hL_le p)
      (mul_nonneg (hK_nn p.2 p.1) (iasGammaHyperpriorPDF_nonneg hβ hϑ p.2))
  have hint : Integrable (fun p : α × (P → ℝ) ↦
      L p * K p.2 p.1 * iasGammaHyperpriorPDF β ϑ p.2) (μ.prod volume) :=
    hprior_int.mono' ((hL_meas.aestronglyMeasurable.mul hK_meas.aestronglyMeasurable).mul
      ((measurable_iasGammaHyperpriorPDF β ϑ).comp measurable_snd).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hL_nn p) (hK_nn p.2 p.1))
          (iasGammaHyperpriorPDF_nonneg hβ hϑ p.2))]
        exact hdom p)
  exact ⟨hint, (integral_mono hint hprior_int hdom).trans hprior_le⟩

private lemma continuous_likelihood_complex (b : M → ℂ) (A : Matrix M P ℂ) :
    Continuous (fun p : (P → ℂ) × (P → ℝ) ↦
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2)) := by
  rw [show (fun p : (P → ℂ) × (P → ℝ) ↦
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2)) =
    fun p ↦ Real.exp (-(1 / 2) * ∑ m : M, ‖(b - A *ᵥ p.1) m‖ ^ 2) by
      ext p; rw [PiLp.norm_sq_eq_of_L2]]
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun m _ ↦ ?_))
  have hcoord : Continuous (fun p : (P → ℂ) × (P → ℝ) ↦ (b - A *ᵥ p.1) m) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst))
  exact hcoord.norm.pow 2

private lemma continuous_likelihood_real (b : M → ℂ) (A : Matrix M P ℂ) :
    Continuous (fun p : (P → ℝ) × (P → ℝ) ↦
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (p.1 i : ℂ))‖ ^ 2)) := by
  rw [show (fun p : (P → ℝ) × (P → ℝ) ↦
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (p.1 i : ℂ))‖ ^ 2)) =
    fun p ↦ Real.exp (-(1 / 2) * ∑ m : M, ‖(b - A *ᵥ fun i ↦ (p.1 i : ℂ)) m‖ ^ 2) by
      ext p; rw [PiLp.norm_sq_eq_of_L2]]
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun m _ ↦ ?_))
  have hcoord : Continuous (fun p : (P → ℝ) × (P → ℝ) ↦ (b - A *ᵥ fun i ↦ (p.1 i : ℂ)) m) := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)))
  exact hcoord.norm.pow 2

private lemma complexUnnormPosterior_integrable_and_le_one
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (iasComplexUnnormPosterior b A β ϑ) ∧ ∫ p, iasComplexUnnormPosterior b A β ϑ p ≤ 1 :=
  unnormPosterior_integrable_and_le_one measurable_iasComplexCondGaussianProd
    iasComplexCondGaussianPDF_nonneg (fun _ _ hθ ↦ iasComplexCondGaussianPDF_of_not_pos hθ _)
    (fun (θ : P → ℝ) hθ ↦ integrable_iasComplexCondGaussianPDF hθ)
    (fun (θ : P → ℝ) hθ ↦ integral_iasComplexCondGaussianPDF hθ)
    (continuous_likelihood_complex b A).measurable (fun _ ↦ (Real.exp_pos _).le)
    (fun p ↦ Real.exp_le_one_iff.mpr (by
      have hsq : 0 ≤ (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2 := by positivity
      linarith)) hβ hϑ

private lemma realUnnormPosterior_integrable_and_le_one
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (iasRealUnnormPosterior b A β ϑ) ∧ ∫ p, iasRealUnnormPosterior b A β ϑ p ≤ 1 :=
  unnormPosterior_integrable_and_le_one measurable_iasRealCondGaussianProd
    iasRealCondGaussianPDF_nonneg (fun _ _ hθ ↦ iasRealCondGaussianPDF_of_not_pos hθ _)
    (fun (θ : P → ℝ) hθ ↦ integrable_iasRealCondGaussianPDF hθ)
    (fun (θ : P → ℝ) hθ ↦ integral_iasRealCondGaussianPDF hθ)
    (continuous_likelihood_real b A).measurable (fun _ ↦ (Real.exp_pos _).le)
    (fun p ↦ Real.exp_le_one_iff.mpr (by
      have hsq : 0 ≤ (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ fun i ↦ (p.1 i : ℂ))‖ ^ 2 := by positivity
      linarith)) hβ hϑ

/-- Joint Lebesgue integrability of `iasComplexUnnormPosterior b A β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integrable_iasComplexUnnormPosterior
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (iasComplexUnnormPosterior b A β ϑ) :=
  (complexUnnormPosterior_integrable_and_le_one b A hβ hϑ).1

/-- Joint Lebesgue integrability of `iasRealUnnormPosterior b A β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integrable_iasRealUnnormPosterior
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (iasRealUnnormPosterior b A β ϑ) :=
  (realUnnormPosterior_integrable_and_le_one b A hβ hϑ).1

/-- Strict positivity of the complex marginal likelihood evidence for `0 < β` and `0 < ϑ`. -/
theorem integral_iasComplexUnnormPosterior_pos
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    0 < ∫ p, iasComplexUnnormPosterior b A β ϑ p := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (iasComplexUnnormPosterior_nonneg b A hβ hϑ))
    (integrable_iasComplexUnnormPosterior b A hβ hϑ)]
  exact lt_of_lt_of_le (isOpen_iasPosDomain.measure_pos volume (iasPosDomain_nonempty P))
    (measure_mono fun p hp ↦ (iasComplexUnnormPosterior_pos b A hβ hϑ hp).ne')

/-- Strict positivity of the real marginal likelihood evidence for `0 < β` and `0 < ϑ`. -/
theorem integral_iasRealUnnormPosterior_pos
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    0 < ∫ p, iasRealUnnormPosterior b A β ϑ p := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (iasRealUnnormPosterior_nonneg b A hβ hϑ))
    (integrable_iasRealUnnormPosterior b A hβ hϑ)]
  exact lt_of_lt_of_le
    ((isOpen_posOrthant P ℝ).measure_pos volume ⟨(0, fun _ ↦ 1), fun _ ↦ one_pos⟩)
    (measure_mono fun p hp ↦ (iasRealUnnormPosterior_pos b A hβ hϑ hp).ne')

/-- Upper bound `∫ p, iasComplexUnnormPosterior b A β ϑ p ≤ 1` for `0 < β` and `0 < ϑ`. -/
theorem integral_iasComplexUnnormPosterior_le_one
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ p, iasComplexUnnormPosterior b A β ϑ p ≤ 1 :=
  (complexUnnormPosterior_integrable_and_le_one b A hβ hϑ).2

/-- Upper bound `∫ p, iasRealUnnormPosterior b A β ϑ p ≤ 1` for `0 < β` and `0 < ϑ`. -/
theorem integral_iasRealUnnormPosterior_le_one
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ p, iasRealUnnormPosterior b A β ϑ p ≤ 1 :=
  (realUnnormPosterior_integrable_and_le_one b A hβ hϑ).2

/-- Normalization of `iasComplexPosteriorPDF b A β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integral_iasComplexPosteriorPDF
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ p, iasComplexPosteriorPDF b A β ϑ p = 1 := by
  simp_rw [iasComplexPosteriorPDF_def]
  rw [MeasureTheory.integral_div, div_self (integral_iasComplexUnnormPosterior_pos b A hβ hϑ).ne']

/-- Normalization of `iasRealPosteriorPDF b A β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integral_iasRealPosteriorPDF
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ p, iasRealPosteriorPDF b A β ϑ p = 1 := by
  simp_rw [iasRealPosteriorPDF_def]
  rw [MeasureTheory.integral_div, div_self (integral_iasRealUnnormPosterior_pos b A hβ hϑ).ne']

private lemma iasComplexConst_pos {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    0 < (2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
      (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ)) :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
    (zpow_pos (mul_pos (Real.Gamma_pos_of_pos hβ) (Real.rpow_pos_of_pos hϑ β)) _)

/-- Bridge from `iasComplexPosteriorPDF` to `ProbabilityTheory.gibbsDensity` on `iasPosDomain P`
with base measure `volume.restrict (iasPosDomain P)` and Gibbs potential
`p ↦ iasGibbsEnergy b A ϑ (β - 2) p.1 p.2`. -/
theorem iasComplexPosteriorPDF_eq_gibbsDensity
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    {p : (P → ℂ) × (P → ℝ)} (hp : p ∈ iasPosDomain P) :
    iasComplexPosteriorPDF b A β ϑ p =
      gibbsDensity (volume.restrict (iasPosDomain P))
        (fun q ↦ iasGibbsEnergy b A ϑ (β - 2) q.1 q.2) p := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))
  have hC : 0 < C := iasComplexConst_pos (P := P) hβ hϑ
  have hZ : ∫ q, iasComplexUnnormPosterior b A β ϑ q =
      C * gibbsPartition (volume.restrict (iasPosDomain P))
        (fun q ↦ iasGibbsEnergy b A ϑ (β - 2) q.1 q.2) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hcongr : ∫ q in iasPosDomain P, iasComplexUnnormPosterior b A β ϑ q =
          ∫ q in iasPosDomain P, C * Real.exp (-iasGibbsEnergy b A ϑ (β - 2) q.1 q.2) :=
        MeasureTheory.setIntegral_congr_fun isOpen_iasPosDomain.measurableSet fun q hq ↦
          exp_neg_iasGibbsEnergy_complex b A hβ hϑ q.1 hq
      rw [hcongr, MeasureTheory.integral_const_mul, gibbsPartition_eq_integral]
    · intro q hq
      rw [iasComplexUnnormPosterior_def, iasComplexCondGaussianPDF_of_not_pos hq, mul_zero,
        zero_mul]
  rw [iasComplexPosteriorPDF_def, iasComplexUnnormPosterior_def,
    exp_neg_iasGibbsEnergy_complex b A hβ hϑ p.1 hp, hZ, gibbsDensity_apply,
    mul_div_mul_left _ _ hC.ne', div_eq_inv_mul]

/-- The Gibbs posterior measure associated with `iasGibbsEnergy b A ϑ (β - 2)` on
`volume.restrict (iasPosDomain P)` is a probability measure for `0 < β` and `0 < ϑ`. -/
theorem isProbabilityMeasure_iasComplexPosterior
    (b : M → ℂ) (A : Matrix M P ℂ) {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    IsProbabilityMeasure
      (gibbsPosterior (volume.restrict (iasPosDomain P))
        (fun p ↦ iasGibbsEnergy b A ϑ (β - 2) p.1 p.2)) := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))
  have hC : 0 < C := iasComplexConst_pos (P := P) hβ hϑ
  have hne : NeZero (volume.restrict (iasPosDomain P)) := ⟨fun h ↦ by
    have hpos := isOpen_iasPosDomain.measure_pos volume (iasPosDomain_nonempty P)
    rw [← Measure.restrict_apply_univ, h] at hpos
    simp only [FunLike.coe_zero, Pi.zero_apply, lt_self_iff_false] at hpos⟩
  have hint : Integrable (fun p : (P → ℂ) × (P → ℝ) ↦
      Real.exp (-iasGibbsEnergy b A ϑ (β - 2) p.1 p.2)) (volume.restrict (iasPosDomain P)) := by
    refine ((integrable_iasComplexUnnormPosterior b A hβ hϑ).integrableOn.const_mul C⁻¹).congr
      (ae_restrict_of_forall_mem isOpen_iasPosDomain.measurableSet fun p hp ↦ ?_)
    dsimp only; rw [iasComplexUnnormPosterior_def, exp_neg_iasGibbsEnergy_complex b A hβ hϑ p.1 hp,
      inv_mul_cancel_left₀ hC.ne']
  exact isProbabilityMeasure_gibbsPosterior hint

end GibbsAndMAP

/-! ### 4. Joint Strict Convexity, Sublevel Compactness, and Unique Global MAP Minimizer -/

section PerspectiveScalar

/-- Exact algebraic Jensen-gap identity for `(z, θ) ↦ ‖z‖ ^ 2 / θ` on `ℂ × (0, ∞)`. -/
theorem perspective_norm_sq_sub (z₁ z₂ : ℂ) {θ₁ θ₂ a b : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (‖z₁‖ ^ 2 / θ₁) + b * (‖z₂‖ ^ 2 / θ₂) -
        ‖a • z₁ + b • z₂‖ ^ 2 / (a * θ₁ + b * θ₂) =
      a * b * ‖θ₂ • z₁ - θ₁ • z₂‖ ^ 2 / (θ₁ * θ₂ * (a * θ₁ + b * θ₂)) := by
  have hden : 0 < a * θ₁ + b * θ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by simpa only [zero_add] using hab
      subst hb1; simpa only [zero_mul, one_mul, zero_add] using hθ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hθ₁) (mul_nonneg hb hθ₂.le)
  have hcomb : ‖a • z₁ + b • z₂‖ ^ 2 =
      (a * z₁.re + b * z₂.re) ^ 2 + (a * z₁.im + b * z₂.im) ^ 2 := by
    rw [← complex_re_sq_add_im_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hdiff : ‖θ₂ • z₁ - θ₁ • z₂‖ ^ 2 =
      (θ₂ * z₁.re - θ₁ * z₂.re) ^ 2 + (θ₂ * z₁.im - θ₁ * z₂.im) ^ 2 := by
    rw [← complex_re_sq_add_im_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [← complex_re_sq_add_im_sq z₁, ← complex_re_sq_add_im_sq z₂, hcomb, hdiff]
  field_simp [hθ₁.ne', hθ₂.ne', hden.ne']; ring

private lemma perspective_coord_le (z₁ z₂ : ℂ) {θ₁ θ₂ w₁ w₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    ‖w₁ • z₁ + w₂ • z₂‖ ^ 2 / (w₁ * θ₁ + w₂ * θ₂) ≤
      w₁ * (‖z₁‖ ^ 2 / θ₁) + w₂ * (‖z₂‖ ^ 2 / θ₂) := by
  have hgap := perspective_norm_sq_sub z₁ z₂ hθ₁ hθ₂ hw₁ hw₂ hw
  have hden : 0 < w₁ * θ₁ + w₂ * θ₂ := by
    rcases eq_or_lt_of_le hw₁ with rfl | hw₁'
    · have hw₂1 : w₂ = 1 := by simpa only [zero_add] using hw
      subst hw₂1; simpa only [zero_mul, one_mul, zero_add] using hθ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hw₁' hθ₁) (mul_nonneg hw₂ hθ₂.le)
  have hrhs : 0 ≤ w₁ * w₂ * ‖θ₂ • z₁ - θ₁ • z₂‖ ^ 2 / (θ₁ * θ₂ * (w₁ * θ₁ + w₂ * θ₂)) :=
    div_nonneg (mul_nonneg (mul_nonneg hw₁ hw₂) (sq_nonneg _))
      (mul_nonneg (mul_pos hθ₁ hθ₂).le hden.le)
  linarith

private lemma hyperprior_coord_le (ϑ : ℝ) {η t₁ t₂ w₁ w₂ : ℝ} (hη : 0 ≤ η)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    (w₁ * t₁ + w₂ * t₂) / ϑ - η * Real.log (w₁ * t₁ + w₂ * t₂) ≤
      w₁ * (t₁ / ϑ - η * Real.log t₁) + w₂ * (t₂ / ϑ - η * Real.log t₂) := by
  have hlog : w₁ * Real.log t₁ + w₂ * Real.log t₂ ≤ Real.log (w₁ * t₁ + w₂ * t₂) :=
    strictConcaveOn_log_Ioi.concaveOn.2 ht₁ ht₂ hw₁ hw₂ hw
  have hmul := mul_le_mul_of_nonneg_left hlog hη
  have hlin : (w₁ * t₁ + w₂ * t₂) / ϑ = w₁ * (t₁ / ϑ) + w₂ * (t₂ / ϑ) := by ring
  linarith

private lemma hyperprior_oneDim_lower_bound {ϑ η t : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (ht : 0 < t) :
    η - η * Real.log (η * ϑ) ≤ t / ϑ - η * Real.log t := by
  have hηϑ : 0 < η * ϑ := mul_pos hη hϑ
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht hηϑ)
  rw [Real.log_div ht.ne' hηϑ.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hη.le
  have hsimp : η * (t / (η * ϑ) - 1) = t / ϑ - η := by field_simp [hη.ne', hϑ.ne']
  linarith

private lemma hyperprior_oneDim_coercive_bounds {ϑ η t B : ℝ}
    (hϑ : 0 < ϑ) (hη : 0 < η) (ht : 0 < t) (hB : t / ϑ - η * Real.log t ≤ B) :
    Real.exp (-B / η) ≤ t ∧ t ≤ 2 * ϑ * (B - η + η * Real.log (2 * η * ϑ)) := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < t / ϑ := div_pos ht hϑ
    have hlog_ge : -B / η ≤ Real.log t := by rw [div_le_iff₀ hη]; linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log ht)
  · have h2ηϑ : 0 < 2 * η * ϑ := mul_pos (mul_pos two_pos hη) hϑ
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht h2ηϑ)
    rw [Real.log_div ht.ne' h2ηϑ.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hη.le
    have hsimp : η * (t / (2 * η * ϑ) - 1) = t / (2 * ϑ) - η := by field_simp [hη.ne', hϑ.ne']
    have htsplit : t / (2 * ϑ) = t / ϑ - t / (2 * ϑ) := by ring
    have hhalf : t / (2 * ϑ) ≤ B - η + η * Real.log (2 * η * ϑ) := by linarith
    linarith [(div_le_iff₀ (mul_pos two_pos hϑ)).mp hhalf]

end PerspectiveScalar

section ConvexityAndCompactness

variable {M P : Type*} [Fintype M] [Fintype P]

private lemma data_misfit_convex_le
    (b : M → ℂ) (A : Matrix M P ℂ) (z₁ z₂ : P → ℂ) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ (w₁ • z₁ + w₂ • z₂))‖ ^ 2 ≤
      w₁ * ((1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z₁)‖ ^ 2) +
        w₂ * ((1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ z₂)‖ ^ 2) := by
  let u₁ : PiLp 2 (fun _ : M ↦ ℂ) := WithLp.toLp 2 (b - A *ᵥ z₁)
  let u₂ : PiLp 2 (fun _ : M ↦ ℂ) := WithLp.toLp 2 (b - A *ᵥ z₂)
  have hlin : WithLp.toLp 2 (b - A *ᵥ (w₁ • z₁ + w₂ • z₂)) = w₁ • u₁ + w₂ • u₂ := by
    ext m
    simp only [u₁, u₂, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have hb_split : b m = ((w₁ : ℂ) + (w₂ : ℂ)) * b m := by
      rw [← Complex.ofReal_add, hw, Complex.ofReal_one, one_mul]
    linear_combination hb_split
  rw [hlin]
  have htri : ‖w₁ • u₁ + w₂ • u₂‖ ≤ w₁ * ‖u₁‖ + w₂ * ‖u₂‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : w₁ * ‖u₁‖ ^ 2 + w₂ * ‖u₂‖ ^ 2 - (w₁ * ‖u₁‖ + w₂ * ‖u₂‖) ^ 2 =
      w₁ * w₂ * (‖u₁‖ - ‖u₂‖) ^ 2 := by
    linear_combination -(w₁ * ‖u₁‖ ^ 2 + w₂ * ‖u₂‖ ^ 2) * hw
  have hnonneg : 0 ≤ w₁ * w₂ * (‖u₁‖ - ‖u₂‖) ^ 2 := mul_nonneg (mul_nonneg hw₁ hw₂) (sq_nonneg _)
  linarith

/-- Joint strict convexity of `iasGibbsEnergy b A ϑ η` on `iasPosDomain P` for `0 < η`,
requiring no rank assumption on `A`. -/
theorem strictConvexOn_iasGibbsEnergy
    (b : M → ℂ) (A : Matrix M P ℂ) (ϑ : ℝ) {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ (iasPosDomain P) (fun p ↦ iasGibbsEnergy b A ϑ η p.1 p.2) := by
  refine ⟨convex_iasPosDomain P, fun p hp q hq hpq w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hdata := data_misfit_convex_le b A p.1 q.1 hw₁.le hw₂.le hw
  by_cases hθeq : p.2 = q.2
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun hz ↦ hpq (Prod.ext hz hθeq))
    have hpersp_strict : ‖w₁ • p.1 i₀ + w₂ • q.1 i₀‖ ^ 2 / (w₁ * p.2 i₀ + w₂ * q.2 i₀) <
        w₁ * (‖p.1 i₀‖ ^ 2 / p.2 i₀) + w₂ * (‖q.1 i₀‖ ^ 2 / q.2 i₀) := by
      have hgap := perspective_norm_sq_sub (p.1 i₀) (q.1 i₀) (hp i₀) (hq i₀) hw₁.le hw₂.le hw
      have hden : 0 < w₁ * p.2 i₀ + w₂ * q.2 i₀ :=
        add_pos (mul_pos hw₁ (hp i₀)) (mul_pos hw₂ (hq i₀))
      have hvec_ne : q.2 i₀ • p.1 i₀ - p.2 i₀ • q.1 i₀ ≠ 0 := by
        rw [← hθeq, ← smul_sub]; exact smul_ne_zero (hp i₀).ne' (sub_ne_zero.mpr hi₀)
      have hrhs_pos : 0 < w₁ * w₂ * ‖q.2 i₀ • p.1 i₀ - p.2 i₀ • q.1 i₀‖ ^ 2 /
          (p.2 i₀ * q.2 i₀ * (w₁ * p.2 i₀ + w₂ * q.2 i₀)) :=
        div_pos (mul_pos (mul_pos hw₁ hw₂) (pow_pos (norm_pos_iff.mpr hvec_ne) 2))
          (mul_pos (mul_pos (hp i₀) (hq i₀)) hden)
      linarith
    have hsum_persp := Finset.sum_lt_sum
      (fun i _ ↦ perspective_coord_le (p.1 i) (q.1 i) (hp i) (hq i) hw₁.le hw₂.le hw)
      ⟨i₀, Finset.mem_univ i₀, hpersp_strict⟩
    have hsum_hyp := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      hyperprior_coord_le ϑ hη.le (hp i) (hq i) hw₁.le hw₂.le hw
    simp only [iasGibbsEnergy_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at *
    linarith
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hθeq
    have hhyp_strict :
        (w₁ * p.2 i₀ + w₂ * q.2 i₀) / ϑ - η * Real.log (w₁ * p.2 i₀ + w₂ * q.2 i₀) <
          w₁ * (p.2 i₀ / ϑ - η * Real.log (p.2 i₀)) +
            w₂ * (q.2 i₀ / ϑ - η * Real.log (q.2 i₀)) := by
      have hlog : w₁ * Real.log (p.2 i₀) + w₂ * Real.log (q.2 i₀) <
          Real.log (w₁ * p.2 i₀ + w₂ * q.2 i₀) :=
        strictConcaveOn_log_Ioi.2 (hp i₀) (hq i₀) hi₀ hw₁ hw₂ hw
      have hmul := mul_lt_mul_of_pos_left hlog hη
      have hlin : (w₁ * p.2 i₀ + w₂ * q.2 i₀) / ϑ = w₁ * (p.2 i₀ / ϑ) + w₂ * (q.2 i₀ / ϑ) := by
        ring
      linarith
    have hsum_hyp := Finset.sum_lt_sum
      (fun i _ ↦ hyperprior_coord_le ϑ hη.le (hp i) (hq i) hw₁.le hw₂.le hw)
      ⟨i₀, Finset.mem_univ i₀, hhyp_strict⟩
    have hsum_persp := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      perspective_coord_le (p.1 i) (q.1 i) (hp i) (hq i) hw₁.le hw₂.le hw
    simp only [iasGibbsEnergy_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at *
    linarith

/-- Continuity of `iasGibbsEnergy b A ϑ η` on the open positive variance orthant
`iasPosDomain P`. -/
theorem continuousOn_iasGibbsEnergy (b : M → ℂ) (A : Matrix M P ℂ) (ϑ η : ℝ) :
    ContinuousOn (fun p : (P → ℂ) × (P → ℝ) ↦ iasGibbsEnergy b A ϑ η p.1 p.2)
      (iasPosDomain P) := by
  have hdata : Continuous (fun p : (P → ℂ) × (P → ℝ) ↦
      (1 / 2) * (∑ m : M, ‖(b - A *ᵥ p.1) m‖ ^ 2)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun m _ ↦ ?_)
    have hmulVec : Continuous (fun p : (P → ℂ) × (P → ℝ) ↦ (b - A *ᵥ p.1) m) := by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_fst))
    exact hmulVec.norm.pow 2
  have hpersp : ContinuousOn (fun p : (P → ℂ) × (P → ℝ) ↦
      (1 / 2) * (∑ i : P, ‖p.1 i‖ ^ 2 / p.2 i)) (iasPosDomain P) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
      ContinuousOn.div ((((continuous_apply i).comp continuous_fst).norm.pow 2).continuousOn)
        (((continuous_apply i).comp continuous_snd).continuousOn) fun p hp ↦ (hp i).ne')
  have hhyp : ContinuousOn (fun p : (P → ℂ) × (P → ℝ) ↦
      ∑ i : P, (p.2 i / ϑ - η * Real.log (p.2 i))) (iasPosDomain P) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hcoord : Continuous (fun p : (P → ℂ) × (P → ℝ) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact (hcoord.div_const ϑ).continuousOn.sub (continuousOn_const.mul
      (ContinuousOn.log hcoord.continuousOn fun p hp ↦ (hp i).ne'))
  exact ContinuousOn.congr ((hdata.continuousOn.add hpersp).add hhyp) fun p _ ↦
    iasGibbsEnergy_eq_sum b A ϑ η p.1 p.2

/-- Compactness of every sublevel set of `iasGibbsEnergy b A ϑ η` inside `iasPosDomain P` for
`0 < ϑ` and `0 < η`. -/
theorem isCompact_iasSublevel
    (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (C : ℝ) :
    IsCompact {p ∈ iasPosDomain P | iasGibbsEnergy b A ϑ η p.1 p.2 ≤ C} := by
  let m₀ : ℝ := η - η * Real.log (η * ϑ)
  let B : ℝ := C - ((Fintype.card P - 1 : ℕ) : ℝ) * m₀
  let δ : ℝ := Real.exp (-B / η)
  let Mθ : ℝ := max δ (2 * ϑ * (B - η + η * Real.log (2 * η * ϑ)))
  let C' : ℝ := max 0 (C - (Fintype.card P : ℝ) * m₀)
  let R : ℝ := Real.sqrt (2 * C' * Mθ)
  let K : Set ((P → ℂ) × (P → ℝ)) :=
    (Set.pi Set.univ fun _ : P ↦ Metric.closedBall (0 : ℂ) R) ×ˢ
      (Set.pi Set.univ fun _ : P ↦ Set.Icc δ Mθ)
  have hδ : 0 < δ := Real.exp_pos _
  have hK_pos : K ⊆ iasPosDomain P := fun p hp i ↦ lt_of_lt_of_le hδ (hp.2 i (Set.mem_univ i)).1
  have hsub_eq : {p ∈ iasPosDomain P | iasGibbsEnergy b A ϑ η p.1 p.2 ≤ C} =
      K ∩ (fun p : (P → ℂ) × (P → ℝ) ↦ iasGibbsEnergy b A ϑ η p.1 p.2) ⁻¹' Set.Iic C := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    refine ⟨fun ⟨hp, hle⟩ ↦ ⟨?_, hle⟩, fun ⟨hpK, hle⟩ ↦ ⟨hK_pos hpK, hle⟩⟩
    have hdata_nn : 0 ≤ (1 / 2) * ‖WithLp.toLp 2 (b - A *ᵥ p.1)‖ ^ 2 := by positivity
    have hpersp_nn : 0 ≤ (1 / 2) * (∑ j : P, ‖p.1 j‖ ^ 2 / p.2 j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le)
    have hhyp_sum_le : ∑ j : P, (p.2 j / ϑ - η * Real.log (p.2 j)) ≤ C := by
      rw [iasGibbsEnergy_def] at hle; linarith
    have hθ_bounds : ∀ i : P, p.2 i ∈ Set.Icc δ Mθ := fun i ↦ by
      classical
      have herase_ge : ((Fintype.card P - 1 : ℕ) : ℝ) * m₀ ≤
          ∑ j ∈ Finset.univ.erase i, (p.2 j / ϑ - η * Real.log (p.2 j)) := by
        rw [show ((Fintype.card P - 1 : ℕ) : ℝ) * m₀ = ∑ _j ∈ Finset.univ.erase i, m₀ by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, nsmul_eq_mul]]
        exact Finset.sum_le_sum fun j _ ↦ hyperprior_oneDim_lower_bound hϑ hη (hp j)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : P ↦ p.2 j / ϑ - η * Real.log (p.2 j)) (Finset.mem_univ i)
      have hi_le : p.2 i / ϑ - η * Real.log (p.2 i) ≤ B := by
        change p.2 i / ϑ - η * Real.log (p.2 i) ≤ C - ((Fintype.card P - 1 : ℕ) : ℝ) * m₀
        linarith
      obtain ⟨hlo, hhi⟩ := hyperprior_oneDim_coercive_bounds hϑ hη (hp i) hi_le
      exact ⟨hlo, le_trans hhi (le_max_right _ _)⟩
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ hθ_bounds i⟩
    have hhyp_all_ge : (Fintype.card P : ℝ) * m₀ ≤ ∑ j : P, (p.2 j / ϑ - η * Real.log (p.2 j)) := by
      rw [show (Fintype.card P : ℝ) * m₀ = ∑ _j : P, m₀ by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
      exact Finset.sum_le_sum fun j _ ↦ hyperprior_oneDim_lower_bound hϑ hη (hp j)
    have hsingle_persp := Finset.single_le_sum (f := fun j : P ↦ ‖p.1 j‖ ^ 2 / p.2 j)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le) (Finset.mem_univ i)
    have hpersp_i_le : (1 / 2) * (‖p.1 i‖ ^ 2 / p.2 i) ≤ C' :=
      le_trans (by rw [iasGibbsEnergy_def] at hle; linarith) (le_max_right _ _)
    have hsq_le : ‖p.1 i‖ ^ 2 ≤ 2 * C' * Mθ := by
      have h1 : ‖p.1 i‖ ^ 2 ≤ 2 * C' * p.2 i := (div_le_iff₀ (hp i)).mp (by linarith)
      have hC'_nn : 0 ≤ C' := le_max_left _ _
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hθ_bounds i).2 (by positivity))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hclosed := ((continuousOn_iasGibbsEnergy b A ϑ η).mono hK_pos).preimage_isClosed_of_isClosed
    hK_compact.isClosed (isClosed_Iic (a := C))
  rw [hsub_eq]; exact hK_compact.of_isClosed_subset hclosed Set.inter_subset_left

/-- Existence and uniqueness of the global MAP minimizer of `iasGibbsEnergy b A ϑ η` on
`iasPosDomain P` for `0 < ϑ` and `0 < η`, with no rank assumption on `A`. -/
theorem existsUnique_iasMAP (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    ∃! p : (P → ℂ) × (P → ℝ),
      p ∈ iasPosDomain P ∧ IsMinOn (fun q ↦ iasGibbsEnergy b A ϑ η q.1 q.2) (iasPosDomain P) p := by
  let f : (P → ℂ) × (P → ℝ) → ℝ := fun q ↦ iasGibbsEnergy b A ϑ η q.1 q.2
  let p₀ : (P → ℂ) × (P → ℝ) := (0, fun _ ↦ 1)
  have hp₀ : p₀ ∈ iasPosDomain P := fun _ ↦ one_pos
  obtain ⟨pStar, hpStarS, hpStarMinS⟩ := (isCompact_iasSublevel b A hϑ hη (f p₀)).exists_isMinOn
    ⟨p₀, hp₀, le_rfl⟩ ((continuousOn_iasGibbsEnergy b A ϑ η).mono fun _ hp ↦ hp.1)
  have hpStar_min : IsMinOn f (iasPosDomain P) pStar := fun q hq ↦ if hle : f q ≤ f p₀ then
    hpStarMinS ⟨hq, hle⟩ else le_trans (hpStarMinS ⟨hp₀, le_rfl⟩) (le_of_not_ge hle)
  refine ⟨pStar, ⟨hpStarS.1, hpStar_min⟩, fun q ⟨hq_mem, hq_min⟩ ↦ ?_⟩
  by_contra hne
  have hmid_mem := convex_iasPosDomain P hq_mem hpStarS.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hstrict := (strictConvexOn_iasGibbsEnergy b A ϑ hη).2 hq_mem hpStarS.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hq_le : f q ≤ f ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar) := hq_min hmid_mem
  have hp_le : f pStar ≤ f ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar) := hpStar_min hmid_mem
  linarith

/-- The unique global MAP minimizer `(z_MAP, θ_MAP)` of `iasGibbsEnergy` on `iasPosDomain P` for
`0 < ϑ` and `0 < η`. -/
noncomputable def iasMAP (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    (P → ℂ) × (P → ℝ) := (existsUnique_iasMAP b A hϑ hη).choose

/-- `iasMAP b A hϑ hη` belongs to `iasPosDomain P`. -/
theorem iasMAP_mem (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    iasMAP b A hϑ hη ∈ iasPosDomain P := (existsUnique_iasMAP b A hϑ hη).choose_spec.1.1

@[simp]
theorem iasMAP_snd_pos
    (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (i : P) :
    0 < (iasMAP b A hϑ hη).2 i := iasMAP_mem b A hϑ hη i

/-- `iasMAP b A hϑ hη` minimizes `iasGibbsEnergy b A ϑ η` over `iasPosDomain P`. -/
theorem iasMAP_isMinOn (b : M → ℂ) (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    IsMinOn (fun q ↦ iasGibbsEnergy b A ϑ η q.1 q.2) (iasPosDomain P) (iasMAP b A hϑ hη) :=
  (existsUnique_iasMAP b A hϑ hη).choose_spec.1.2

/-- Pointwise optimality inequality for `iasMAP b A hϑ hη` against any `q ∈ iasPosDomain P`. -/
theorem iasGibbsEnergy_iasMAP_le (b : M → ℂ) (A : Matrix M P ℂ)
    {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) {q : (P → ℂ) × (P → ℝ)} (hq : q ∈ iasPosDomain P) :
    iasGibbsEnergy b A ϑ η (iasMAP b A hϑ hη).1 (iasMAP b A hϑ hη).2 ≤
      iasGibbsEnergy b A ϑ η q.1 q.2 := iasMAP_isMinOn b A hϑ hη hq

/-- Uniqueness characterization of `iasMAP`. -/
theorem eq_iasMAP_of_isMinOn {b : M → ℂ} {A : Matrix M P ℂ} {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η)
    {p : (P → ℂ) × (P → ℝ)} (hp : p ∈ iasPosDomain P)
    (hmin : IsMinOn (fun q ↦ iasGibbsEnergy b A ϑ η q.1 q.2) (iasPosDomain P) p) :
    p = iasMAP b A hϑ hη := (existsUnique_iasMAP b A hϑ hη).choose_spec.2 p ⟨hp, hmin⟩

/-- Variational characterization of `iasMAP` for unnormalized posteriors with `C > 0`. -/
theorem isMaxOn_posterior_iff_eq_iasMAP
    {b : M → ℂ} {A : Matrix M P ℂ} {ϑ η C : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) (hC : 0 < C)
    {p : (P → ℂ) × (P → ℝ)} (hp : p ∈ iasPosDomain P) :
    IsMaxOn (fun q : (P → ℂ) × (P → ℝ) ↦ C * Real.exp (-iasGibbsEnergy b A ϑ η q.1 q.2))
        (iasPosDomain P) p ↔ p = iasMAP b A hϑ hη := by
  rw [isMaxOn_posterior_iff_isMinOn_iasGibbsEnergy b A ϑ η hC p]
  exact ⟨eq_iasMAP_of_isMinOn hϑ hη hp, fun h ↦ h ▸ iasMAP_isMinOn b A hϑ hη⟩

/-- Closed-form global MAP minimizer at zero observation `b = 0`. -/
@[simp, grind =]
theorem iasMAP_zero (A : Matrix M P ℂ) {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    iasMAP (0 : M → ℂ) A hϑ hη = (0, fun _ ↦ η * ϑ) := by
  symm; refine eq_iasMAP_of_isMinOn hϑ hη (fun _ ↦ mul_pos hη hϑ) fun q hq ↦ ?_
  change iasGibbsEnergy (0 : M → ℂ) A ϑ η 0 (fun _ ↦ η * ϑ) ≤ iasGibbsEnergy 0 A ϑ η q.1 q.2
  rw [iasGibbsEnergy_def, iasGibbsEnergy_def]
  have hzero_misfit : ‖WithLp.toLp 2 ((0 : M → ℂ) - A *ᵥ 0)‖ ^ 2 = 0 := by
    simp only [Matrix.mulVec_zero, sub_self, WithLp.toLp_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hzero_persp : ∑ i : P, ‖(0 : P → ℂ) i‖ ^ 2 / (η * ϑ) = 0 := by
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Finset.sum_const_zero]
  have hdiv : η * ϑ / ϑ = η := mul_div_cancel_right₀ η hϑ.ne'
  have hdata_nn : 0 ≤ (1 / 2) * ‖WithLp.toLp 2 ((0 : M → ℂ) - A *ᵥ q.1)‖ ^ 2 := by positivity
  have hpersp_nn : 0 ≤ (1 / 2) * (∑ i : P, ‖q.1 i‖ ^ 2 / q.2 i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hq i).le)
  have hhyp_le : ∑ i : P, (η * ϑ / ϑ - η * Real.log (η * ϑ)) ≤
      ∑ i : P, (q.2 i / ϑ - η * Real.log (q.2 i)) := by
    simp_rw [hdiv]; exact Finset.sum_le_sum fun i _ ↦ hyperprior_oneDim_lower_bound hϑ hη (hq i)
  linarith

/-- Variational equivalence for the normalized complex joint Bayes posterior density. -/
theorem isMaxOn_iasComplexPosteriorPDF_iff_eq_iasMAP
    {b : M → ℂ} {A : Matrix M P ℂ} {β ϑ : ℝ} (hϑ : 0 < ϑ) (hβ : 2 < β)
    {p : (P → ℂ) × (P → ℝ)} (hp : p ∈ iasPosDomain P) :
    IsMaxOn (iasComplexPosteriorPDF b A β ϑ) (iasPosDomain P) p ↔
      p = iasMAP b A hϑ (by linarith : 0 < β - 2) := by
  have hβ0 : 0 < β := by linarith
  let Z : ℝ := ∫ q, iasComplexUnnormPosterior b A β ϑ q
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))
  have hCZ : 0 < C / Z := div_pos (iasComplexConst_pos (P := P) hβ0 hϑ)
    (integral_iasComplexUnnormPosterior_pos b A hβ0 hϑ)
  have heq : ∀ q ∈ iasPosDomain P, iasComplexPosteriorPDF b A β ϑ q =
      (C / Z) * Real.exp (-iasGibbsEnergy b A ϑ (β - 2) q.1 q.2) := fun q hq ↦ by
    rw [iasComplexPosteriorPDF_def, iasComplexUnnormPosterior_def,
      exp_neg_iasGibbsEnergy_complex b A hβ0 hϑ q.1 hq]
    dsimp only [C, Z]; ring
  have hmax_iff : IsMaxOn (iasComplexPosteriorPDF b A β ϑ) (iasPosDomain P) p ↔
      IsMaxOn (fun q : (P → ℂ) × (P → ℝ) ↦
        (C / Z) * Real.exp (-iasGibbsEnergy b A ϑ (β - 2) q.1 q.2)) (iasPosDomain P) p := by
    simp only [isMaxOn_iff]
    exact forall₂_congr fun q hq ↦ by rw [heq q hq, heq p hp]
  exact hmax_iff.trans (isMaxOn_posterior_iff_eq_iasMAP hϑ (by linarith : 0 < β - 2) hCZ hp)

/-- Variational equivalence for the normalized real joint Bayes posterior density against the
lifted IAS Gibbs energy. -/
theorem isMaxOn_iasRealPosteriorPDF_iff_isMinOn_iasGibbsEnergy
    {b : M → ℂ} {A : Matrix M P ℂ} {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ)
    {p : (P → ℝ) × (P → ℝ)} (hp : ∀ i, 0 < p.2 i) :
    IsMaxOn (iasRealPosteriorPDF b A β ϑ) {q | ∀ i, 0 < q.2 i} p ↔
      IsMinOn (fun q : (P → ℝ) × (P → ℝ) ↦
          iasGibbsEnergy b A ϑ (β - 3 / 2) (fun i ↦ (q.1 i : ℂ)) q.2)
        {q | ∀ i, 0 < q.2 i} p := by
  let Z : ℝ := ∫ q, iasRealUnnormPosterior b A β ϑ q
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card P : ℝ) / 2) *
    (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
    (zpow_pos (mul_pos (Real.Gamma_pos_of_pos hβ) (Real.rpow_pos_of_pos hϑ β)) _)
  have hCZ : 0 < C / Z := div_pos hC (integral_iasRealUnnormPosterior_pos b A hβ hϑ)
  have heq : ∀ q : (P → ℝ) × (P → ℝ), (∀ i, 0 < q.2 i) → iasRealPosteriorPDF b A β ϑ q =
      (C / Z) * Real.exp (-iasGibbsEnergy b A ϑ (β - 3 / 2) (fun i ↦ (q.1 i : ℂ)) q.2) :=
    fun q hq ↦ by
      rw [iasRealPosteriorPDF_def, iasRealUnnormPosterior_def,
        exp_neg_iasGibbsEnergy_real b A hβ hϑ q.1 hq]
      dsimp only [C, Z]; ring
  simp only [isMaxOn_iff, isMinOn_iff, Set.mem_ofPred_eq]
  refine forall₂_congr fun q hq ↦ ?_
  rw [heq q hq, heq p hp, mul_le_mul_iff_right₀ hCZ, Real.exp_le_exp, neg_le_neg_iff]

private lemma iasGibbsEnergy_realPart_le
    (b : M → ℝ) (A : Matrix M P ℝ) (ϑ η : ℝ) (z : P → ℂ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasGibbsEnergy (fun m ↦ (b m : ℂ)) (A.map Complex.ofReal) ϑ η (fun i ↦ ((z i).re : ℂ)) θ ≤
      iasGibbsEnergy (fun m ↦ (b m : ℂ)) (A.map Complex.ofReal) ϑ η z θ := by
  rw [iasGibbsEnergy_eq_sum, iasGibbsEnergy_eq_sum]
  have hdata : ∑ m : M, ‖((fun m' ↦ (b m' : ℂ)) - A.map Complex.ofReal *ᵥ
      fun i ↦ ((z i).re : ℂ)) m‖ ^ 2 ≤
      ∑ m : M, ‖((fun m' ↦ (b m' : ℂ)) - A.map Complex.ofReal *ᵥ z) m‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hre : ((fun m' ↦ (b m' : ℂ)) - A.map Complex.ofReal *ᵥ
        fun i ↦ ((z i).re : ℂ)) m =
        (((fun m' ↦ (b m' : ℂ)) - A.map Complex.ofReal *ᵥ z) m).re := by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.sub_re,
        Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; nlinarith
  have hpersp : ∑ i : P, ‖((z i).re : ℂ)‖ ^ 2 / θ i ≤ ∑ i : P, ‖z i‖ ^ 2 / θ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    exact div_le_div_of_nonneg_right (by nlinarith) (hθ i).le
  linarith

/-- Variational characterization of the real joint Bayes posterior mode for real observations
`b : M → ℝ` and real dictionary `A : Matrix M P ℝ` lifted into `ℂ`. -/
theorem isMaxOn_iasRealPosteriorPDF_iff_eq_iasMAP
    {b : M → ℝ} {A : Matrix M P ℝ} {β ϑ : ℝ} (hϑ : 0 < ϑ) (hβ : 3 / 2 < β)
    {p : (P → ℝ) × (P → ℝ)} (hp : ∀ i, 0 < p.2 i) :
    IsMaxOn (iasRealPosteriorPDF (fun m ↦ (b m : ℂ)) (A.map Complex.ofReal) β ϑ)
        {q | ∀ i, 0 < q.2 i} p ↔
      (fun i ↦ (p.1 i : ℂ), p.2) =
        iasMAP (fun m ↦ (b m : ℂ)) (A.map Complex.ofReal) hϑ (by linarith : 0 < β - 3 / 2) := by
  let bℂ : M → ℂ := fun m ↦ (b m : ℂ)
  let Aℂ : Matrix M P ℂ := A.map Complex.ofReal
  let η : ℝ := β - 3 / 2
  have hη : 0 < η := by dsimp [η]; linarith
  rw [isMaxOn_iasRealPosteriorPDF_iff_isMinOn_iasGibbsEnergy (by linarith : 0 < β) hϑ hp]
  refine ⟨fun hmin ↦ ?_, fun heq q hq ↦ ?_⟩
  · exact eq_iasMAP_of_isMinOn hϑ hη hp fun w hw ↦
      (isMinOn_iff.mp hmin (fun i ↦ (w.1 i).re, w.2) hw).trans
        (iasGibbsEnergy_realPart_le b A ϑ η w.1 hw)
  · have hopt := isMinOn_iff.mp (iasMAP_isMinOn bℂ Aℂ hϑ hη) (fun i ↦ (q.1 i : ℂ), q.2) hq
    rw [← heq] at hopt; exact hopt

end ConvexityAndCompactness

end Papers.arxiv_2602_18593

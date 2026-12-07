module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Mohammad Amin Zarrabian,
   Parastoo Sadeghi, Mikael Skoglund, "On Privacy Mechanism Design Under a Bounded $α$-Lift
   Leakage Constraint with $χ^2$-Utility", arXiv:2610.13685 (v1),
   https://arxiv.org/abs/2610.13685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2610_13685.Mechanisms

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Perturbation Coordinates, Uniform Taylor Remainder, and Quadratic Surrogate Problem

This module formalizes Section III (lines 264–435) of `arXiv:2610.13685v1`:
* Whitened perturbation coordinates $Z_u = D_X^{-1/2}(P_{X|U=u} - P_X)$, likelihood-ratio
  perturbations $h_u = D_X^{-1/2} Z_u$, Euclidean perturbation radius $r_u = \|Z_u\|_2$, and
  identities `\eqref{proper1}`, `\eqref{proper2}`, `\eqref{likelihood-coordinate}`, and
  `\eqref{weighted-moments}`.
* **Lemma 1**: Uniform third-order Taylor remainder estimate
  `\eqref{uniform}` for $(\mathcal{L}^\alpha(X \to u))^\alpha = 1 + A_\alpha r_u^2 + R_u$ with
  $|R_u| \le K_{\alpha, \rho} \|h_u\|_\infty r_u^2$ on $\|h_u\|_\infty \le \rho < 1$, monotonicity
  of $K_{\alpha, \rho}$ in $\rho$, and $K_{2, \rho} = 0$, $K_{3, \rho} = 1$.
* **Lemma 2**: Posterior-coordinate identities
  `\eqref{posterior-inverse}`, `\eqref{utility-coordinate}`, and `\eqref{prior-singular-pair}` for
  $W = D_Y^{-1/2} P_{X|Y}^{-1} D_X^{1/2}$ and $B = D_X^{-1/2} P_{X|Y} D_Y^{1/2}$, contraction
  $\|Ba\|_2 \le \|a\|_2$, expansion $\|Wz\|_2 \ge \|z\|_2$, and existence of a unit dominant right
  singular vector $v^\star$ of $W$ orthogonal to $\sqrt{P_X}$.
* **Proposition 2**: Closed-form solution and binary equiprobable
  attainment for the quadratic surrogate problem `\eqref{tt}` (`\eqref{surrogatevalue}`).

## Main declarations

* `Papers.arxiv_2610_13685.perturbationZ`, `Papers.arxiv_2610_13685.likelihoodPerturbationH`,
  `Papers.arxiv_2610_13685.perturbationRadius`,
  `Papers.arxiv_2610_13685.likelihood_coordinate_eq`
* `Papers.arxiv_2610_13685.quadCoeffA`, `Papers.arxiv_2610_13685.taylorMaxM`,
  `Papers.arxiv_2610_13685.taylorCoeffK`, `Papers.arxiv_2610_13685.liftTaylorRemainder`,
  `Papers.arxiv_2610_13685.lem_uniform_remainder`
* `Papers.arxiv_2610_13685.whitenedInverseW`, `Papers.arxiv_2610_13685.whitenedLeakageB`,
  `Papers.arxiv_2610_13685.maxSingularValueW`,
  `Papers.arxiv_2610_13685.IsDominantCenteredSingularVector`,
  `Papers.arxiv_2610_13685.lem_coordinates_posterior_inverse`,
  `Papers.arxiv_2610_13685.lem_coordinates_utility`,
  `Papers.arxiv_2610_13685.lem_coordinates_prior_singular_pair`,
  `Papers.arxiv_2610_13685.lem_coordinates_orth_maps_orth`,
  `Papers.arxiv_2610_13685.lem_coordinates_exists_dominant_centered_singular_vector`
* `Papers.arxiv_2610_13685.liftBudgetB`, `Papers.arxiv_2610_13685.surrogateRadiusSq`,
  `Papers.arxiv_2610_13685.surrogateRadius`, `Papers.arxiv_2610_13685.surrogateValue`,
  `Papers.arxiv_2610_13685.prop_surrogate_upper_bound`,
  `Papers.arxiv_2610_13685.prop_surrogate_binary_attainment`

## Source correspondence

* Section III (lines 264–435) in `main.tex`
  (`arXiv:2610.13685v1`), Equations `\eqref{proper1}`–`\eqref{surrogate-upper}`, Lemmas 1–2, and
  Proposition 2.
-/

@[expose] public section

namespace Papers.arxiv_2610_13685

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Perturbation coordinates and weighted moment identities -/

section PerturbationCoordinates

variable {X Y U : Type*}

/-- The whitened perturbation vector $Z_u = D_X^{-1/2}(P - P_X)$ from Section III (line 266). -/
noncomputable def perturbationZ [Fintype X] [DecidableEq X] (P_X P : X → ℝ) : X → ℝ :=
  diagInvSqrt P_X *ᵥ (P - P_X)

/-- Coordinate formula for `perturbationZ`. -/
@[simp] theorem perturbationZ_apply [Fintype X] [DecidableEq X] (P_X P : X → ℝ) (x : X) :
    perturbationZ P_X P x = (√(P_X x))⁻¹ * (P x - P_X x) := by simp [perturbationZ]

/-- The likelihood-ratio perturbation $h_u(x) = P(x) / P_X(x) - 1 = (D_X^{-1/2} Z_u)(x)$ from
Section III (line 266). -/
noncomputable def likelihoodPerturbationH (P_X P : X → ℝ) : X → ℝ := fun x ↦ P x / P_X x - 1

/-- Coordinate formula for `likelihoodPerturbationH`. -/
@[simp] theorem likelihoodPerturbationH_apply (P_X P : X → ℝ) (x : X) :
    likelihoodPerturbationH P_X P x = P x / P_X x - 1 := rfl

/-- The Euclidean perturbation radius $r_u = \|Z_u\|_2$ from Section III (line 266). -/
noncomputable def perturbationRadius [Fintype X] [DecidableEq X] (P_X P : X → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (perturbationZ P_X P)‖

/-- Nonnegativity of the Euclidean perturbation radius $r_u = \|Z_u\|_2$. -/
theorem perturbationRadius_nonneg [Fintype X] [DecidableEq X] (P_X P : X → ℝ) :
    0 ≤ perturbationRadius P_X P := norm_nonneg _

variable [Fintype X]

/-- Relation $h_u = D_X^{-1/2} Z_u$ and $Z_u = D_X^{1/2} h_u$ between likelihood-ratio and whitened
perturbation coordinates. -/
theorem likelihoodPerturbationH_eq_diagInvSqrt_mulVec [DecidableEq X] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P : X → ℝ) :
    likelihoodPerturbationH P_X P = diagInvSqrt P_X *ᵥ perturbationZ P_X P := by
  ext x; simp only [likelihoodPerturbationH_apply, diagInvSqrt_mulVec, perturbationZ_apply]
  have hsqrt : √(P_X x) * √(P_X x) = P_X x := Real.mul_self_sqrt (hPX.nonneg x)
  have hne : P_X x ≠ 0 := hPX.ne_zero x
  have hsqrt_ne : √(P_X x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hPX.pos x)
  calc P x / P_X x - 1 = (P x - P_X x) / P_X x := by field_simp [hne]
    _ = (P x - P_X x) / (√(P_X x) * √(P_X x)) := by rw [hsqrt]
    _ = (√(P_X x))⁻¹ * ((√(P_X x))⁻¹ * (P x - P_X x)) := by field_simp [hsqrt_ne]

/-- Relation $Z_u = D_X^{1/2} h_u$ expressing whitened perturbation from likelihood ratios. -/
theorem perturbationZ_eq_diagSqrt_mulVec [DecidableEq X] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P : X → ℝ) :
    perturbationZ P_X P = diagSqrt P_X *ᵥ likelihoodPerturbationH P_X P := by
  rw [likelihoodPerturbationH_eq_diagInvSqrt_mulVec hPX, Matrix.mulVec_mulVec,
    diagSqrt_mul_diagInvSqrt hPX, Matrix.one_mulVec]

/-- **Equation `\eqref{likelihood-coordinate}`**:
$P(x) = P_X(x)(1 + h_u(x))$ and $P = P_X + D_X^{1/2} Z_u$. -/
theorem likelihood_coordinate_eq {P_X : X → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (P : X → ℝ) (x : X) : P x = P_X x * (1 + likelihoodPerturbationH P_X P x) := by
  simp only [likelihoodPerturbationH_apply, add_sub_cancel]
  exact (mul_div_cancel₀ (P x) (hPX.ne_zero x)).symm

/-- Vector decomposition $P = P_X + D_X^{1/2} Z_u$ in whitened coordinates. -/
theorem posterior_eq_add_diagSqrt_mulVec [DecidableEq X] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P : X → ℝ) :
    P = P_X + diagSqrt P_X *ᵥ perturbationZ P_X P := by
  rw [perturbationZ, Matrix.mulVec_mulVec, diagSqrt_mul_diagInvSqrt hPX, Matrix.one_mulVec,
    add_sub_cancel]

/-- **Equation `\eqref{weighted-moments}` (first identity)**: $\sum_x P_X(x) h_u(x) = 0$. -/
theorem weighted_sum_likelihoodPerturbationH_eq_zero {P_X P : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) :
    ∑ x, P_X x * likelihoodPerturbationH P_X P x = 0 := by
  calc ∑ x, P_X x * (P x / P_X x - 1)
      = ∑ x, (P x - P_X x) := Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_sub, mul_div_cancel₀ _ (hPX.ne_zero x), mul_one]
    _ = ∑ x, P x - ∑ x, P_X x := Finset.sum_sub_distrib _ _
    _ = 0 := by rw [hP.2, hPX.sum_eq_one, sub_self]

/-- **Equation `\eqref{proper1}`**: $Z_u \perp \sqrt{P_X}$, i.e.,
$\langle Z_u, \sqrt{P_X} \rangle = 0$. -/
theorem inner_perturbationZ_sqrtVec_eq_zero [DecidableEq X] {P_X P : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) :
    ⟪WithLp.toLp 2 (perturbationZ P_X P), WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  calc ∑ x, ⟪(WithLp.toLp 2 (perturbationZ P_X P)).ofLp x,
        (WithLp.toLp 2 (sqrtVec P_X)).ofLp x⟫_ℝ
      = ∑ x, (P x - P_X x) := Finset.sum_congr rfl fun x _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial, sqrtVec_apply, perturbationZ_apply]
          exact mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr (hPX.pos x)) (P x - P_X x)
    _ = ∑ x, P x - ∑ x, P_X x := Finset.sum_sub_distrib _ _
    _ = 0 := by rw [hP.2, hPX.sum_eq_one, sub_self]

/-- **Equation `\eqref{weighted-moments}` (second identity)**: $r_u^2 = \sum_x P_X(x) h_u(x)^2$. -/
theorem perturbationRadius_sq_eq_weighted_sq [DecidableEq X] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P : X → ℝ) :
    perturbationRadius P_X P ^ 2 = ∑ x, P_X x * (likelihoodPerturbationH P_X P x) ^ 2 := by
  rw [perturbationRadius, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, perturbationZ_apply,
    likelihoodPerturbationH_apply, mul_pow, inv_pow, Real.sq_sqrt (hPX.nonneg x)]
  have hne : P_X x ≠ 0 := hPX.ne_zero x
  field_simp [hne]

/-- The squared perturbation radius equals $\chi^2(P \Vert P_X)$. -/
theorem perturbationRadius_sq_eq_chiSqVec [DecidableEq X] {P_X : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (P : X → ℝ) :
    perturbationRadius P_X P ^ 2 = chiSqVec P P_X := (chiSqVec_eq_norm_sq hPX P).symm

/-- **Equation `\eqref{proper2}`**: $\sum_u P_U(u) Z_u = 0$ for any posterior mixture. -/
theorem sum_mul_perturbationZ_eq_zero [DecidableEq X] [Fintype Y] [Fintype U] {P_Y : Y → ℝ}
    (M : PosteriorMixture Y U P_Y) (A : Matrix X Y ℝ) {P_X : X → ℝ} (hAPY : A *ᵥ P_Y = P_X) :
    ∑ u, M.p u • perturbationZ P_X (M.posteriorX A u) = 0 := by
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, perturbationZ_apply]
  have h1 : ∑ u, M.p u * ((√(P_X x))⁻¹ * (M.posteriorX A u x - P_X x)) =
      (√(P_X x))⁻¹ * (∑ u, M.p u * M.posteriorX A u x - (∑ u, M.p u) * P_X x) := by
    calc ∑ u, M.p u * ((√(P_X x))⁻¹ * (M.posteriorX A u x - P_X x))
        = ∑ u, ((√(P_X x))⁻¹ * (M.p u * M.posteriorX A u x) -
            (√(P_X x))⁻¹ * (M.p u * P_X x)) := Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (√(P_X x))⁻¹ * (∑ u, M.p u * M.posteriorX A u x - (∑ u, M.p u) * P_X x) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [h1, M.barycenter_posteriorX A hAPY x, M.p_prob.2, one_mul, sub_self, mul_zero]

/-- **Equation `\eqref{lift-h}`**:
$(\mathcal{L}^\alpha(X \to u))^\alpha = \sum_x P_X(x) (1 + h_u(x))^\alpha$. -/
theorem alphaLiftPow_eq_sum_one_add_likelihoodPerturbationH (P_X P : X → ℝ) (α : ℝ) :
    alphaLiftPow P P_X α = ∑ x, P_X x * (1 + likelihoodPerturbationH P_X P x) ^ α := by
  simp [alphaLiftPow_def, likelihoodPerturbationH]

end PerturbationCoordinates

/-! ### 2. Lemma 1: Uniform Taylor remainder (`\label{lem:uniform}`, `\eqref{uniform}`) -/

section UniformRemainder

variable {X : Type*} [Fintype X]

/-- Quadratic Taylor coefficient $A_\alpha = \alpha(\alpha - 1) / 2$ from Lemma 1. -/
noncomputable def quadCoeffA (α : ℝ) : ℝ := α * (α - 1) / 2

/-- Maximum third-derivative factor
$M_{\alpha, \rho} = \max\{(1 - \rho)^{\alpha - 3}, (1 + \rho)^{\alpha - 3}\}$ from Lemma 1. -/
noncomputable def taylorMaxM (α ρ : ℝ) : ℝ := max ((1 - ρ) ^ (α - 3)) ((1 + ρ) ^ (α - 3))

/-- Uniform cubic remainder constant
$K_{\alpha, \rho} = \frac{|\alpha(\alpha - 1)(\alpha - 2)|}{6} M_{\alpha, \rho}$ from Lemma 1. -/
noncomputable def taylorCoeffK (α ρ : ℝ) : ℝ := |α * (α - 1) * (α - 2)| / 6 * taylorMaxM α ρ

/-- The third-order Taylor remainder $R_u = (\mathcal{L}^\alpha(X \to u))^\alpha -
(1 + A_\alpha r_u^2)$ in Lemma 1 (`\eqref{uniform}`). -/
noncomputable def liftTaylorRemainder [DecidableEq X] (P_X P : X → ℝ) (α : ℝ) : ℝ :=
  alphaLiftPow P P_X α - (1 + quadCoeffA α * perturbationRadius P_X P ^ 2)

/-- Strict positivity of the quadratic coefficient $A_\alpha = \alpha(\alpha - 1)/2$ for
$\alpha > 1$. -/
theorem quadCoeffA_pos {α : ℝ} (hα : 1 < α) : 0 < quadCoeffA α := by
  dsimp [quadCoeffA]
  have h0 : 0 < α := zero_lt_one.trans hα
  have h1 : 0 < α - 1 := sub_pos.mpr hα
  positivity

/-- Special case $\alpha = 2$: $A_2 = 1$. -/
@[simp] theorem quadCoeffA_two : quadCoeffA 2 = 1 := by norm_num [quadCoeffA]

/-- Strict positivity of $M_{\alpha, \rho}$ for $\rho < 1$. -/
theorem taylorMaxM_pos (α : ℝ) {ρ : ℝ} (hρ1 : ρ < 1) : 0 < taylorMaxM α ρ :=
  (Real.rpow_pos_of_pos (sub_pos.mpr hρ1) _).trans_le (le_max_left _ _)

/-- Nonnegativity of the uniform remainder constant $K_{\alpha, \rho}$ for $\rho < 1$. -/
theorem taylorCoeffK_nonneg (α : ℝ) {ρ : ℝ} (hρ1 : ρ < 1) : 0 ≤ taylorCoeffK α ρ :=
  mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (taylorMaxM_pos α hρ1).le

/-- Special case $\alpha = 2$: $K_{2, \rho} = 0$, so the quadratic expansion is exact. -/
@[simp] theorem taylorCoeffK_two (ρ : ℝ) : taylorCoeffK 2 ρ = 0 := by norm_num [taylorCoeffK]

/-- Special case $\alpha = 3$: $K_{3, \rho} = 1$ for every $\rho$. -/
@[simp] theorem taylorCoeffK_three (ρ : ℝ) : taylorCoeffK 3 ρ = 1 := by
  norm_num [taylorCoeffK, taylorMaxM]

/-- For every $s \in [-\rho, \rho]$ with $\rho < 1$, $(1 + s)^{\alpha - 3} \le M_{\alpha, \rho}$. -/
theorem rpow_one_add_le_taylorMaxM (α : ℝ) {ρ s : ℝ} (hρ1 : ρ < 1) (hs : s ∈ Icc (-ρ) ρ) :
    (1 + s) ^ (α - 3) ≤ taylorMaxM α ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rcases le_total (α - 3) 0 with hα3 | hα3
  · exact (Real.rpow_le_rpow_of_nonpos h1ρ (by linarith [hs.1]) hα3).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hα3).trans (le_max_right _ _)

/-- Monotonicity of $M_{\alpha, \rho}$ in $\rho$ on $[0, 1)$ (used in Proposition 3, line 713). -/
theorem taylorMaxM_mono_rho (α : ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    taylorMaxM α ρ₁ ≤ taylorMaxM α ρ₂ := by
  refine max_le ?_ (rpow_one_add_le_taylorMaxM α hρ₂ (s := ρ₁) ⟨by linarith, by linarith⟩)
  simpa [sub_eq_add_neg] using
    rpow_one_add_le_taylorMaxM α hρ₂ (s := -ρ₁) ⟨by linarith, by linarith⟩

/-- Monotonicity of $K_{\alpha, \rho}$ in $\rho$ on $[0, 1)$ (used in Proposition 3, line 713). -/
theorem taylorCoeffK_mono_rho (α : ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    taylorCoeffK α ρ₁ ≤ taylorCoeffK α ρ₂ :=
  mul_le_mul_of_nonneg_left (taylorMaxM_mono_rho α hρ₁ h12 hρ₂)
    (div_nonneg (abs_nonneg _) (by positivity))

/-- Decomposition $(\mathcal{L}^\alpha(P \Vert P_X))^\alpha = 1 + A_\alpha r_u^2 + R_u$. -/
theorem alphaLiftPow_eq_add_liftTaylorRemainder [DecidableEq X] (P_X P : X → ℝ) (α : ℝ) :
    alphaLiftPow P P_X α =
      1 + quadCoeffA α * perturbationRadius P_X P ^ 2 + liftTaylorRemainder P_X P α := by
  dsimp [liftTaylorRemainder]; ring

/-- **Lemma 1 (`\label{lem:uniform}`, `\eqref{uniform}`)**: if $\|h_u\|_\infty \le \rho < 1$, then
$(\mathcal{L}^\alpha(X \to u))^\alpha = 1 + A_\alpha r_u^2 + R_u$ with
$|R_u| \le K_{\alpha, \rho} \|h_u\|_\infty r_u^2$. -/
theorem abs_liftTaylorRemainder_le [DecidableEq X] {P_X P : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) (α : ℝ) {ρ : ℝ} (hρ1 : ρ < 1)
    (h_inf : ‖likelihoodPerturbationH P_X P‖ ≤ ρ) :
    |liftTaylorRemainder P_X P α| ≤
      taylorCoeffK α ρ * ‖likelihoodPerturbationH P_X P‖ * perturbationRadius P_X P ^ 2 := by
  let h : X → ℝ := likelihoodPerturbationH P_X P
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ α
  let f₁ : ℝ → ℝ := fun t ↦ α * (1 + t) ^ (α - 1)
  let f₂ : ℝ → ℝ := fun t ↦ α * (α - 1) * (1 + t) ^ (α - 2)
  let f₃ : ℝ → ℝ := fun t ↦ α * (α - 1) * (α - 2) * (1 + t) ^ (α - 3)
  have h_pos : ∀ s ∈ Icc (-ρ) ρ, 0 < 1 + s := fun s hs ↦ by linarith [hs.1]
  have h_rpow_deriv : ∀ (β : ℝ), ∀ s ∈ Icc (-ρ) ρ,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ β) (β * (1 + s) ^ (β - 1)) s := fun β s hs ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    simpa using h1.rpow_const (Or.inl (h_pos s hs).ne')
  have hf₁ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f (f₁ s) s := h_rpow_deriv α
  have hf₂ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f₁ (f₂ s) s := fun s hs ↦ by
    convert (h_rpow_deriv (α - 1) s hs).const_mul α using 1
    dsimp [f₂]; rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hf₃ : ∀ s ∈ Icc (-ρ) ρ, HasDerivAt f₂ (f₃ s) s := fun s hs ↦ by
    convert (h_rpow_deriv (α - 2) s hs).const_mul (α * (α - 1)) using 1
    dsimp [f₃]; rw [show α - 2 - 1 = α - 3 by ring]; ring
  have hbound : ∀ s ∈ Icc (-ρ) ρ, |f₃ s| ≤ 6 * taylorCoeffK α ρ := fun s hs ↦ by
    dsimp [f₃, taylorCoeffK]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (h_pos s hs) _)]
    calc |α * (α - 1) * (α - 2)| * (1 + s) ^ (α - 3)
        ≤ |α * (α - 1) * (α - 2)| * taylorMaxM α ρ :=
          mul_le_mul_of_nonneg_left (rpow_one_add_le_taylorMaxM α hρ1 hs) (abs_nonneg _)
      _ = 6 * (|α * (α - 1) * (α - 2)| / 6 * taylorMaxM α ρ) := by ring
  have h_rem_eq : liftTaylorRemainder P_X P α =
      ∑ x, P_X x * (f (h x) - (f 0 + f₁ 0 * h x + f₂ 0 / 2 * (h x) ^ 2)) := by
    have hf0 : ∀ t : ℝ, f 0 + f₁ 0 * t + f₂ 0 / 2 * t ^ 2 =
        1 + α * t + quadCoeffA α * t ^ 2 := fun t ↦ by simp [f, f₁, f₂, quadCoeffA]
    simp_rw [hf0]
    have hsum1 : ∑ x, P_X x * (1 + α * h x + quadCoeffA α * (h x) ^ 2) =
        1 + quadCoeffA α * perturbationRadius P_X P ^ 2 := by
      calc ∑ x, P_X x * (1 + α * h x + quadCoeffA α * (h x) ^ 2)
          = ∑ x, P_X x + α * ∑ x, P_X x * h x + quadCoeffA α * ∑ x, P_X x * (h x) ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 1 + quadCoeffA α * perturbationRadius P_X P ^ 2 := by
              rw [hPX.sum_eq_one, weighted_sum_likelihoodPerturbationH_eq_zero hPX hP,
                ← perturbationRadius_sq_eq_weighted_sq hPX P, mul_zero, add_zero]
    rw [liftTaylorRemainder, alphaLiftPow_eq_sum_one_add_likelihoodPerturbationH, ← hsum1,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (mul_sub _ _ _).symm
  rw [h_rem_eq, perturbationRadius_sq_eq_weighted_sq hPX P, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hx_le_norm : |h x| ≤ ‖h‖ := norm_le_pi_norm h x
  have hx_mem : h x ∈ Icc (-ρ) ρ := abs_le.mp (hx_le_norm.trans h_inf)
  have htaylor := abs_sub_taylor2_le_of_abs_deriv3_le hf₁ hf₂ hf₃ hbound hx_mem
  rw [abs_mul, abs_of_pos (hPX.pos x),
    show taylorCoeffK α ρ * ‖h‖ * (P_X x * (h x) ^ 2) =
      P_X x * (taylorCoeffK α ρ * ‖h‖ * (h x) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (hPX.nonneg x)
  calc |f (h x) - (f 0 + f₁ 0 * h x + f₂ 0 / 2 * (h x) ^ 2)|
      ≤ 6 * taylorCoeffK α ρ / 6 * |h x| ^ 3 := htaylor
    _ = taylorCoeffK α ρ * |h x| * (h x) ^ 2 := by rw [pow_three, ← sq_abs (h x), sq]; ring
    _ ≤ taylorCoeffK α ρ * ‖h‖ * (h x) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx_le_norm (taylorCoeffK_nonneg α hρ1)) (sq_nonneg _)

/-- Combined statement of **Lemma 1 (`\label{lem:uniform}`, `\eqref{uniform}`)**. -/
theorem lem_uniform_remainder [DecidableEq X] {P_X P : X → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hP : IsProbDist P) (α : ℝ) {ρ : ℝ} (hρ1 : ρ < 1)
    (h_inf : ‖likelihoodPerturbationH P_X P‖ ≤ ρ) :
    alphaLiftPow P P_X α =
        1 + quadCoeffA α * perturbationRadius P_X P ^ 2 + liftTaylorRemainder P_X P α ∧
      |liftTaylorRemainder P_X P α| ≤
        taylorCoeffK α ρ * ‖likelihoodPerturbationH P_X P‖ * perturbationRadius P_X P ^ 2 :=
  ⟨alphaLiftPow_eq_add_liftTaylorRemainder P_X P α,
    abs_liftTaylorRemainder_le hPX hP α hρ1 h_inf⟩

end UniformRemainder

/-! ### 3. Lemma 2: Posterior-coordinate identities -/

section PosteriorCoordinates

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The whitened inverse leakage matrix $W = D_Y^{-1/2} P_{X|Y}^{-1} D_X^{1/2}$ (line 341). -/
noncomputable def whitenedInverseW (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) : Matrix K K ℝ :=
  diagInvSqrt P_Y * A⁻¹ * diagSqrt P_X

/-- The whitened forward leakage matrix $B = D_X^{-1/2} P_{X|Y} D_Y^{1/2} = W^{-1}$ (line 385). -/
noncomputable def whitenedLeakageB (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) : Matrix K K ℝ :=
  diagInvSqrt P_X * A * diagSqrt P_Y

/-- Left inverse identity $W B = I$ for whitened leakage matrices. -/
theorem whitenedInverseW_mul_whitenedLeakageB {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hAdet : IsUnit A.det) :
    whitenedInverseW P_X P_Y A * whitenedLeakageB P_X P_Y A = 1 := by
  dsimp [whitenedInverseW, whitenedLeakageB]
  calc diagInvSqrt P_Y * A⁻¹ * diagSqrt P_X * (diagInvSqrt P_X * A * diagSqrt P_Y)
      = diagInvSqrt P_Y * A⁻¹ * (diagSqrt P_X * diagInvSqrt P_X) * A * diagSqrt P_Y := by
          simp only [Matrix.mul_assoc]
    _ = diagInvSqrt P_Y * (A⁻¹ * A) * diagSqrt P_Y := by
          rw [diagSqrt_mul_diagInvSqrt hPX, Matrix.mul_one, Matrix.mul_assoc (diagInvSqrt P_Y)]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.mul_one, diagInvSqrt_mul_diagSqrt hPY]

/-- Right inverse identity $B W = I$ for whitened leakage matrices. -/
theorem whitenedLeakageB_mul_whitenedInverseW {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hAdet : IsUnit A.det) :
    whitenedLeakageB P_X P_Y A * whitenedInverseW P_X P_Y A = 1 := by
  dsimp [whitenedInverseW, whitenedLeakageB]
  calc diagInvSqrt P_X * A * diagSqrt P_Y * (diagInvSqrt P_Y * A⁻¹ * diagSqrt P_X)
      = diagInvSqrt P_X * A * (diagSqrt P_Y * diagInvSqrt P_Y) * A⁻¹ * diagSqrt P_X := by
          simp only [Matrix.mul_assoc]
    _ = diagInvSqrt P_X * (A * A⁻¹) * diagSqrt P_X := by
          rw [diagSqrt_mul_diagInvSqrt hPY, Matrix.mul_one, Matrix.mul_assoc (diagInvSqrt P_X)]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one, diagInvSqrt_mul_diagSqrt hPX]

/-- **Lemma 2, Eq. `\eqref{posterior-inverse}`**:
$q - P_Y = P_{X|Y}^{-1} D_X^{1/2} Z_u$ for $P_{X|U=u} = A q$. -/
theorem lem_coordinates_posterior_inverse {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    {A : Matrix K K ℝ} (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) (q : K → ℝ) :
    q - P_Y = A⁻¹ *ᵥ (diagSqrt P_X *ᵥ perturbationZ P_X (A *ᵥ q)) := by
  rw [perturbationZ, Matrix.mulVec_mulVec _ (diagSqrt P_X) (diagInvSqrt P_X),
    diagSqrt_mul_diagInvSqrt hPX, Matrix.one_mulVec, ← hAPY, ← Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec]

/-- **Lemma 2, Eq. `\eqref{utility-coordinate}`**:
$\chi^2(q \Vert P_Y) = \|W Z_u\|_2^2$ for $P_{X|U=u} = A q$. -/
theorem lem_coordinates_utility {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) (q : K → ℝ) :
    chiSqVec q P_Y =
      ‖(whitenedInverseW P_X P_Y A).toEuclideanLin
        (WithLp.toLp 2 (perturbationZ P_X (A *ᵥ q)))‖ ^ 2 := by
  rw [chiSqVec_eq_norm_sq hPY q, lem_coordinates_posterior_inverse hPX hAPY hAdet q]
  congr 2; ext y
  change (diagInvSqrt P_Y *ᵥ (A⁻¹ *ᵥ (diagSqrt P_X *ᵥ perturbationZ P_X (A *ᵥ q)))) y =
    (whitenedInverseW P_X P_Y A *ᵥ perturbationZ P_X (A *ᵥ q)) y
  rw [whitenedInverseW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Forward prior singular vector identity $W \sqrt{P_X} = \sqrt{P_Y}$. -/
theorem whitenedInverseW_mulVec_sqrtVec {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) :
    whitenedInverseW P_X P_Y A *ᵥ sqrtVec P_X = sqrtVec P_Y := by
  rw [whitenedInverseW, ← Matrix.mulVec_mulVec _ (diagInvSqrt P_Y * A⁻¹) (diagSqrt P_X),
    diagSqrt_mulVec_sqrtVec hPX, ← hAPY, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hAdet, Matrix.mul_one, diagInvSqrt_mulVec_self hPY]

/-- Adjoint prior singular vector identity $W^T \sqrt{P_Y} = \sqrt{P_X}$. -/
theorem whitenedInverseW_transpose_mulVec_sqrtVec {P_X P_Y : K → ℝ}
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hA : IsColumnStochastic A)
    (hAdet : IsUnit A.det) :
    (whitenedInverseW P_X P_Y A)ᵀ *ᵥ sqrtVec P_Y = sqrtVec P_X := by
  have h1 : diagInvSqrt P_Y *ᵥ sqrtVec P_Y = fun _ ↦ (1 : ℝ) := by
    ext y
    rw [diagInvSqrt_mulVec, sqrtVec_apply, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hPY.pos y))]
  have hAT : Aᵀ *ᵥ (fun _ : K ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext y; simp [Matrix.mulVec, dotProduct, hA.col_sum y]
  have hAinvT : (A⁻¹)ᵀ *ᵥ (fun _ : K ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    calc (A⁻¹)ᵀ *ᵥ (fun _ : K ↦ (1 : ℝ))
        = (A⁻¹)ᵀ *ᵥ (Aᵀ *ᵥ (fun _ : K ↦ (1 : ℝ))) := by rw [hAT]
      _ = ((A * A⁻¹)ᵀ) *ᵥ (fun _ : K ↦ (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
      _ = fun _ ↦ (1 : ℝ) := by
          rw [Matrix.mul_nonsing_inv _ hAdet, Matrix.transpose_one, Matrix.one_mulVec]
  rw [whitenedInverseW, Matrix.transpose_mul, Matrix.transpose_mul, diagSqrt_transpose,
    diagInvSqrt_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hAinvT]
  ext x; simp

/-- **Lemma 2, Eq. `\eqref{prior-singular-pair}`**:
$W \sqrt{P_X} = \sqrt{P_Y}$ and $W^T \sqrt{P_Y} = \sqrt{P_X}$. -/
theorem lem_coordinates_prior_singular_pair {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) :
    whitenedInverseW P_X P_Y A *ᵥ sqrtVec P_X = sqrtVec P_Y ∧
      (whitenedInverseW P_X P_Y A)ᵀ *ᵥ sqrtVec P_Y = sqrtVec P_X :=
  ⟨whitenedInverseW_mulVec_sqrtVec hPX hPY hAPY hAdet,
    whitenedInverseW_transpose_mulVec_sqrtVec hPY hA hAdet⟩

/-- **Lemma 2 (Centered subspace invariance)**: $W$ maps the subspace orthogonal to $\sqrt{P_X}$
into the subspace orthogonal to $\sqrt{P_Y}$. -/
theorem lem_coordinates_orth_maps_orth {P_X P_Y : K → ℝ} (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAdet : IsUnit A.det) {z : K → ℝ}
    (hz : ⟪WithLp.toLp 2 z, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) :
    ⟪(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 z),
      WithLp.toLp 2 (sqrtVec P_Y)⟫_ℝ = 0 := by
  let W := whitenedInverseW P_X P_Y A
  have hadj : ⟪W.toEuclideanLin (WithLp.toLp 2 z), WithLp.toLp 2 (sqrtVec P_Y)⟫_ℝ =
      ⟪WithLp.toLp 2 z, Wᵀ.toEuclideanLin (WithLp.toLp 2 (sqrtVec P_Y))⟫_ℝ := by
    have hconj : Wᵀ = Wᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hWT : Wᵀ.toEuclideanLin (WithLp.toLp 2 (sqrtVec P_Y)) = WithLp.toLp 2 (sqrtVec P_X) := by
    ext x; exact congrFun (whitenedInverseW_transpose_mulVec_sqrtVec hPY hA hAdet) x
  rw [hadj, hWT, hz]

/-- **Lemma 2 (Cauchy–Schwarz contraction of $B = W^{-1}$, lines 385–390)**:
$\|B a\|_2 \le \|a\|_2$ for all $a \in \mathbb{R}^K$. -/
theorem norm_whitenedLeakageB_toEuclideanLin_le {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (a : EuclideanSpace ℝ K) :
    ‖(whitenedLeakageB P_X P_Y A).toEuclideanLin a‖ ≤ ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h_row : ∀ x : K,
      ‖((whitenedLeakageB P_X P_Y A).toEuclideanLin a).ofLp x‖ ^ 2 ≤
        ∑ y, A x y * ‖a.ofLp y‖ ^ 2 := fun x ↦ by
    have hcoord : ((whitenedLeakageB P_X P_Y A).toEuclideanLin a).ofLp x =
        (√(P_X x))⁻¹ * ∑ y, (√(A x y) * √(P_Y y)) * (√(A x y) * a.ofLp y) := by
      change (whitenedLeakageB P_X P_Y A *ᵥ a.ofLp) x = _
      rw [whitenedLeakageB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagInvSqrt_mulVec]
      congr 1; rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [diagSqrt_mulVec]
      calc A x y * (√(P_Y y) * a.ofLp y)
          = (√(A x y) * √(A x y)) * (√(P_Y y) * a.ofLp y) := by
              rw [Real.mul_self_sqrt (hA.nonneg x y)]
        _ = (√(A x y) * √(P_Y y)) * (√(A x y) * a.ofLp y) := by ring
    rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, inv_pow, Real.sq_sqrt (hPX.nonneg x)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y ↦ √(A x y) * √(P_Y y)) (fun y ↦ √(A x y) * a.ofLp y)
    have hsum_PY : ∑ y, (√(A x y) * √(P_Y y)) ^ 2 = P_X x := by
      rw [← hAPY]; simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hA.nonneg x y), Real.sq_sqrt (hPY.nonneg y)]
    have hsum_a : ∑ y, (√(A x y) * a.ofLp y) ^ 2 = ∑ y, A x y * ‖a.ofLp y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hA.nonneg x y), Real.norm_eq_abs, sq_abs]
    rw [hsum_PY, hsum_a] at hcs
    calc (P_X x)⁻¹ * (∑ y, (√(A x y) * √(P_Y y)) * (√(A x y) * a.ofLp y)) ^ 2
        ≤ (P_X x)⁻¹ * (P_X x * ∑ y, A x y * ‖a.ofLp y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (hPX.nonneg x))
      _ = ∑ y, A x y * ‖a.ofLp y‖ ^ 2 := inv_mul_cancel_left₀ (hPX.ne_zero x) _
  calc ∑ x, ‖((whitenedLeakageB P_X P_Y A).toEuclideanLin a).ofLp x‖ ^ 2
      ≤ ∑ x, ∑ y, A x y * ‖a.ofLp y‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ h_row x
    _ = ∑ y, (∑ x, A x y) * ‖a.ofLp y‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y, ‖a.ofLp y‖ ^ 2 := by simp [hA.col_sum]

/-- **Lemma 2 (Lower expansion bound for $W$)**: $\|z\|_2 \le \|W z\|_2$ for all
$z \in \mathbb{R}^K$. -/
theorem norm_le_norm_whitenedInverseW_toEuclideanLin {P_X P_Y : K → ℝ}
    (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) (z : EuclideanSpace ℝ K) :
    ‖z‖ ≤ ‖(whitenedInverseW P_X P_Y A).toEuclideanLin z‖ := by
  have hBW : (whitenedLeakageB P_X P_Y A).toEuclideanLin
      ((whitenedInverseW P_X P_Y A).toEuclideanLin z) = z := by
    ext x
    change (whitenedLeakageB P_X P_Y A *ᵥ (whitenedInverseW P_X P_Y A *ᵥ z.ofLp)) x = z.ofLp x
    rw [Matrix.mulVec_mulVec, whitenedLeakageB_mul_whitenedInverseW hPX hPY hAdet,
      Matrix.one_mulVec]
  simpa only [hBW] using norm_whitenedLeakageB_toEuclideanLin_le hPX hPY hA hAPY
    ((whitenedInverseW P_X P_Y A).toEuclideanLin z)

/-- The largest singular value $\sigma_{\max}(W)$ of $W = D_Y^{-1/2} P_{X|Y}^{-1} D_X^{1/2}$. -/
noncomputable def maxSingularValueW (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) : ℝ :=
  (whitenedInverseW P_X P_Y A).singularValue 0

/-- Equality between $\sigma_{\max}(W)$ and the spectral norm of $W$. -/
theorem maxSingularValueW_eq_spectralNorm (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) :
    maxSingularValueW P_X P_Y A = Matrix.spectralNorm (whitenedInverseW P_X P_Y A) :=
  Matrix.singularValue_zero_eq_spectralNorm _

/-- Nonnegativity of $\sigma_{\max}(W)$. -/
theorem maxSingularValueW_nonneg (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) :
    0 ≤ maxSingularValueW P_X P_Y A := Matrix.singularValue_nonneg _ 0

/-- Spectral-norm operator inequality $\|W z\|_2 \le \sigma_{\max}(W) \|z\|_2$. -/
theorem norm_whitenedInverseW_mulVec_le (P_X P_Y : K → ℝ) (A : Matrix K K ℝ)
    (z : EuclideanSpace ℝ K) :
    ‖(whitenedInverseW P_X P_Y A).toEuclideanLin z‖ ≤ maxSingularValueW P_X P_Y A * ‖z‖ := by
  rw [maxSingularValueW_eq_spectralNorm]; exact Matrix.norm_toEuclideanLin_le_spectralNorm _ z

/-- Lower bound $\sigma_{\max}(W) \ge 1$ for invertible column-stochastic channels. -/
theorem one_le_maxSingularValueW {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X)
    (hPY : IsStrictlyPositiveDist P_Y) {A : Matrix K K ℝ} (hA : IsColumnStochastic A)
    (hAPY : A *ᵥ P_Y = P_X) (hAdet : IsUnit A.det) :
    1 ≤ maxSingularValueW P_X P_Y A := by
  let u₀ : EuclideanSpace ℝ K := WithLp.toLp 2 (sqrtVec P_X)
  have hu₀ : ‖u₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, norm_sq_sqrtVec hPX.1])
  calc (1 : ℝ) = ‖u₀‖ := hu₀.symm
    _ ≤ ‖(whitenedInverseW P_X P_Y A).toEuclideanLin u₀‖ :=
        norm_le_norm_whitenedInverseW_toEuclideanLin hPX hPY hA hAPY hAdet u₀
    _ ≤ maxSingularValueW P_X P_Y A * ‖u₀‖ := norm_whitenedInverseW_mulVec_le P_X P_Y A u₀
    _ = maxSingularValueW P_X P_Y A := by rw [hu₀, mul_one]

/-- A vector $v^\star \in \mathbb{R}^K$ is a unit dominant centered right singular vector of $W$
(Section III, line 402) if $\|v^\star\|_2 = 1$, $v^\star \perp \sqrt{P_X}$, and
$\|W v^\star\|_2 = \sigma_{\max}(W)$. -/
def IsDominantCenteredSingularVector (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) (v : K → ℝ) : Prop :=
  ‖WithLp.toLp 2 v‖ = 1 ∧
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0 ∧
    ‖(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 v)‖ =
      maxSingularValueW P_X P_Y A

/-- **Lemma 2 (Existence of a centered dominant right singular vector of $W$, line 355)**:
when $|K| \ge 2$, a unit right singular vector $v^\star$ associated with $\sigma_{\max}(W)$ can be
chosen orthogonal to $\sqrt{P_X}$. -/
theorem lem_coordinates_exists_dominant_centered_singular_vector (hK : 2 ≤ Fintype.card K)
    {P_X P_Y : K → ℝ} (hPX : IsStrictlyPositiveDist P_X) (hPY : IsStrictlyPositiveDist P_Y)
    {A : Matrix K K ℝ} (hA : IsColumnStochastic A) (hAPY : A *ᵥ P_Y = P_X)
    (hAdet : IsUnit A.det) :
    ∃ v : K → ℝ, IsDominantCenteredSingularVector P_X P_Y A v := by
  let W := whitenedInverseW P_X P_Y A
  let u₀ : EuclideanSpace ℝ K := WithLp.toLp 2 (sqrtVec P_X)
  let uY : EuclideanSpace ℝ K := WithLp.toLp 2 (sqrtVec P_Y)
  have hu₀_norm : ‖u₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, norm_sq_sqrtVec hPX.1])
  have huY_norm : ‖uY‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow, norm_sq_sqrtVec hPY.1])
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  have hWu₀ : W.toEuclideanLin u₀ = uY := by
    ext y; exact congrFun (whitenedInverseW_mulVec_sqrtVec hPX hPY hAPY hAdet) y
  let L : Submodule ℝ (EuclideanSpace ℝ K) := (ℝ ∙ u₀)ᗮ
  have hL_pos : 0 < Module.finrank ℝ L := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    have hspan : Module.finrank ℝ (ℝ ∙ u₀) = 1 := finrank_span_singleton hu₀_ne
    rw [finrank_euclideanSpace, hspan] at hadd; dsimp [L]; omega
  obtain ⟨w, hwL, hw_ne⟩ : ∃ w ∈ L, w ≠ 0 := by
    obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hL_pos
    exact ⟨w.1, w.2, Subtype.coe_ne_coe.mpr hw⟩
  let S : Set (EuclideanSpace ℝ K) :=
    Metric.sphere (0 : EuclideanSpace ℝ K) 1 ∩ {v | ⟪v, u₀⟫_ℝ = 0}
  have hS_nonempty : S.Nonempty := by
    refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
    change ⟪‖w‖⁻¹ • w, u₀⟫_ℝ = 0
    rw [inner_smul_left, RCLike.conj_to_real,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwL, mul_zero]
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ K) 1).inter_right
      (isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const)
  let g : EuclideanSpace ℝ K → ℝ := fun v ↦ ‖W.toEuclideanLin v‖
  have hg_cont : Continuous g :=
    continuous_norm.comp (LinearMap.toContinuousLinearMap W.toEuclideanLin).continuous
  obtain ⟨vStar, hvStar_mem, hvStar_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty hg_cont.continuousOn
  have hvStar_norm : ‖vStar‖ = 1 := by simpa using hvStar_mem.1
  have hvStar_orth : ⟪vStar, u₀⟫_ℝ = 0 := hvStar_mem.2
  have hvStar_ge_one : 1 ≤ g vStar := by
    rw [← hvStar_norm]
    exact norm_le_norm_whitenedInverseW_toEuclideanLin hPX hPY hA hAPY hAdet vStar
  have h_perp_le : ∀ z : EuclideanSpace ℝ K, ⟪z, u₀⟫_ℝ = 0 → g z ≤ g vStar * ‖z‖ := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hzne
    · simp [g]
    · have hu_mem : ‖z‖⁻¹ • z ∈ S := by
        refine ⟨by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)], ?_⟩
        change ⟪‖z‖⁻¹ • z, u₀⟫_ℝ = 0
        rw [inner_smul_left, RCLike.conj_to_real, hz, mul_zero]
      have hle : g (‖z‖⁻¹ • z) ≤ g vStar := hvStar_max hu_mem
      have hhom : g (‖z‖⁻¹ • z) = ‖z‖⁻¹ * g z := by
        dsimp [g]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
      rw [hhom] at hle
      calc g z = ‖z‖ * (‖z‖⁻¹ * g z) := by
            rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzne), one_mul]
        _ ≤ ‖z‖ * g vStar := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
        _ = g vStar * ‖z‖ := mul_comm _ _
  have h_all_le : ∀ z : EuclideanSpace ℝ K, g z ≤ g vStar * ‖z‖ := by
    intro z
    let c : ℝ := ⟪z, u₀⟫_ℝ
    let zp : EuclideanSpace ℝ K := z - c • u₀
    have hzp_orth : ⟪zp, u₀⟫_ℝ = 0 := by
      dsimp [zp]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu₀_inner, mul_one, sub_self]
    have hz_decomp : c • u₀ + zp = z := add_sub_cancel _ _
    have h_orth_z : ⟪c • u₀, zp⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_smul_right, hzp_orth, mul_zero]
    have h_norm_z_sq : ‖z‖ ^ 2 = c ^ 2 + ‖zp‖ ^ 2 := by
      rw [← hz_decomp, norm_add_sq_real, h_orth_z, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, hu₀_norm, mul_one, sq_abs]
    have hWzp_orth : ⟪W.toEuclideanLin (c • u₀), W.toEuclideanLin zp⟫_ℝ = 0 := by
      have horth : ⟪W.toEuclideanLin zp, uY⟫_ℝ = 0 :=
        lem_coordinates_orth_maps_orth hPY hA hAdet (z := zp.ofLp) hzp_orth
      rw [map_smul, hWu₀, inner_smul_left, RCLike.conj_to_real, real_inner_comm, horth, mul_zero]
    have h_norm_Wz_sq : (g z) ^ 2 = c ^ 2 + (g zp) ^ 2 := by
      dsimp [g]
      rw [← hz_decomp, map_add, norm_add_sq_real, hWzp_orth, mul_zero, add_zero, map_smul,
        hWu₀, norm_smul, Real.norm_eq_abs, huY_norm, mul_one, sq_abs]
    have h_zp_sq : (g zp) ^ 2 ≤ (g vStar) ^ 2 * ‖zp‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h_perp_le zp hzp_orth) 2
    have h_c_sq : c ^ 2 ≤ (g vStar) ^ 2 * c ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg c) (by nlinarith [hvStar_ge_one])
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, h_norm_Wz_sq, h_norm_z_sq, mul_add]
    exact add_le_add h_c_sq h_zp_sq
  have hg_eq : g vStar = maxSingularValueW P_X P_Y A := by
    refine le_antisymm ?_ ?_
    · simpa [g, hvStar_norm] using norm_whitenedInverseW_mulVec_le P_X P_Y A vStar
    · rw [maxSingularValueW_eq_spectralNorm]
      exact (Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr h_all_le
  exact ⟨vStar.ofLp, hvStar_norm, hvStar_orth, hg_eq⟩

end PosteriorCoordinates

/-! ### 4. Proposition 2: Surrogate problem (`\label{prop:surrogate}`, `\eqref{tt}`) -/

section SurrogateProblem

variable {K U : Type*} [Fintype K] [DecidableEq K]

/-- Privacy budget parameter $b_\epsilon = e^{\alpha \epsilon} - 1$ from Section III (line 336). -/
noncomputable def liftBudgetB (α ε : ℝ) : ℝ := Real.exp (α * ε) - 1

/-- Squared surrogate radius $r_0^2(\epsilon) = b_\epsilon / A_\alpha$ (line 336). -/
noncomputable def surrogateRadiusSq (α ε : ℝ) : ℝ := liftBudgetB α ε / quadCoeffA α

/-- Surrogate radius $r_0(\epsilon) = \sqrt{b_\epsilon / A_\alpha}$ (line 336). -/
noncomputable def surrogateRadius (α ε : ℝ) : ℝ := √(surrogateRadiusSq α ε)

/-- Optimal value $V_0(\epsilon, \alpha) = r_0^2(\epsilon) \sigma_{\max}^2(W)$ of the quadratic
surrogate problem `\eqref{tt}` from Proposition 2 (`\eqref{surrogatevalue}`). -/
noncomputable def surrogateValue (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) (ε α : ℝ) : ℝ :=
  surrogateRadiusSq α ε * maxSingularValueW P_X P_Y A ^ 2

/-- Nonnegativity of the lift privacy budget parameter $b_\epsilon = e^{\alpha\epsilon} - 1$. -/
theorem liftBudgetB_nonneg {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) : 0 ≤ liftBudgetB α ε :=
  sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα hε))

/-- Strict positivity of $b_\epsilon = e^{\alpha\epsilon} - 1$ for $\alpha > 0$ and
$\epsilon > 0$. -/
theorem liftBudgetB_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : 0 < liftBudgetB α ε :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hε))

/-- Nonnegativity of the squared surrogate radius $r_0^2(\epsilon)$ for $\alpha > 1$ and
$\epsilon \ge 0$. -/
theorem surrogateRadiusSq_nonneg {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    0 ≤ surrogateRadiusSq α ε :=
  div_nonneg (liftBudgetB_nonneg (zero_lt_one.trans hα).le hε) (quadCoeffA_pos hα).le

/-- Strict positivity of $r_0^2(\epsilon)$ for $\alpha > 1$ and $\epsilon > 0$. -/
theorem surrogateRadiusSq_pos {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    0 < surrogateRadiusSq α ε :=
  div_pos (liftBudgetB_pos (zero_lt_one.trans hα) hε) (quadCoeffA_pos hα)

/-- Nonnegativity of the surrogate radius $r_0(\epsilon) = \sqrt{r_0^2(\epsilon)}$. -/
theorem surrogateRadius_nonneg (α ε : ℝ) : 0 ≤ surrogateRadius α ε := Real.sqrt_nonneg _

/-- Strict positivity of $r_0(\epsilon)$ for $\alpha > 1$ and $\epsilon > 0$. -/
theorem surrogateRadius_pos {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    0 < surrogateRadius α ε := Real.sqrt_pos.mpr (surrogateRadiusSq_pos hα hε)

/-- Squaring identity $r_0(\epsilon)^2 = r_0^2(\epsilon)$ for $\alpha > 1$ and $\epsilon \ge 0$. -/
theorem surrogateRadius_sq {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    surrogateRadius α ε ^ 2 = surrogateRadiusSq α ε :=
  Real.sq_sqrt (surrogateRadiusSq_nonneg hα hε)

/-- **Equation `\eqref{surrogatevalue}`**:
$V_0(\epsilon, \alpha) = \frac{2(e^{\alpha\epsilon} - 1)}{\alpha(\alpha - 1)}
\sigma_{\max}^2(W)$ for $\alpha \neq 0, 1$. -/
theorem surrogateValue_eq (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) (ε : ℝ) {α : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    surrogateValue P_X P_Y A ε α =
      2 * (Real.exp (α * ε) - 1) / (α * (α - 1)) * maxSingularValueW P_X P_Y A ^ 2 := by
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  dsimp [surrogateValue, surrogateRadiusSq, liftBudgetB, quadCoeffA]
  field_simp [hα0, hα_sub]

/-- **Proposition 2, Eq. `\eqref{surrogate-upper}`**: for any probability weights $P_U$ and
perturbation vectors $Z_u$ satisfying $\|Z_u\|_2^2 \le r_0^2(\epsilon)$,
$\sum_u P_U(u) \|W Z_u\|_2^2 \le V_0(\epsilon, \alpha)$. -/
theorem prop_surrogate_upper_bound [Fintype U] (P_X P_Y : K → ℝ) (A : Matrix K K ℝ) (ε α : ℝ)
    {p : U → ℝ} (hp : IsProbDist p) {Z : U → K → ℝ}
    (hr : ∀ u, ‖WithLp.toLp 2 (Z u)‖ ^ 2 ≤ surrogateRadiusSq α ε) :
    ∑ u, p u * ‖(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 (Z u))‖ ^ 2 ≤
      surrogateValue P_X P_Y A ε α := by
  calc ∑ u, p u * ‖(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 (Z u))‖ ^ 2
      ≤ ∑ u, p u * (surrogateRadiusSq α ε * maxSingularValueW P_X P_Y A ^ 2) := by
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.1 u)
          calc ‖(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 (Z u))‖ ^ 2
              ≤ (maxSingularValueW P_X P_Y A * ‖WithLp.toLp 2 (Z u)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _)
                  (norm_whitenedInverseW_mulVec_le P_X P_Y A (WithLp.toLp 2 (Z u))) 2
            _ = ‖WithLp.toLp 2 (Z u)‖ ^ 2 * maxSingularValueW P_X P_Y A ^ 2 := by ring
            _ ≤ surrogateRadiusSq α ε * maxSingularValueW P_X P_Y A ^ 2 :=
                mul_le_mul_of_nonneg_right (hr u) (sq_nonneg _)
    _ = (∑ u, p u) * surrogateValue P_X P_Y A ε α := (Finset.sum_mul _ _ _).symm
    _ = surrogateValue P_X P_Y A ε α := by rw [hp.2, one_mul]

/-- Equiprobable binary weights $P_U(0) = P_U(1) = 1/2$ on `Fin 2`. -/
noncomputable def binaryEquiprobable : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- `binaryEquiprobable` is a valid probability distribution on `Fin 2`. -/
theorem isProbDist_binaryEquiprobable : IsProbDist binaryEquiprobable := by
  refine ⟨fun _ ↦ by norm_num [binaryEquiprobable], by simp [binaryEquiprobable]⟩

/-- Binary antipodal perturbation pair $Z_0 = r \cdot v$, $Z_1 = -r \cdot v$ on `Fin 2`. -/
def binaryPerturbationPair (r : ℝ) (v : K → ℝ) : Fin 2 → K → ℝ :=
  fun i ↦ if i = 0 then r • v else -(r • v)

/-- **Proposition 2 (Binary equiprobable attainment of the surrogate problem `\eqref{tt}`)**:
for a dominant centered singular vector $v^\star$ of $W$, the binary equiprobable pair
$Z_0 = r_0(\epsilon) v^\star$, $Z_1 = -r_0(\epsilon) v^\star$ satisfies all constraints of
`\eqref{tt}` and attains $V_0(\epsilon, \alpha)$. -/
theorem prop_surrogate_binary_attainment {P_X P_Y : K → ℝ} {A : Matrix K K ℝ} {v : K → ℝ}
    (hv : IsDominantCenteredSingularVector P_X P_Y A v) {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) :
    let Z := binaryPerturbationPair (surrogateRadius α ε) v
    (∑ u : Fin 2, binaryEquiprobable u • Z u = 0) ∧
      (∀ u : Fin 2, ⟪WithLp.toLp 2 (Z u), WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0) ∧
      (∀ u : Fin 2, ‖WithLp.toLp 2 (Z u)‖ ^ 2 = surrogateRadiusSq α ε) ∧
      (∑ u : Fin 2, binaryEquiprobable u *
        ‖(whitenedInverseW P_X P_Y A).toEuclideanLin (WithLp.toLp 2 (Z u))‖ ^ 2 =
          surrogateValue P_X P_Y A ε α) := by
  rcases hv with ⟨hv_norm, hv_orth, hv_W⟩
  let r₀ := surrogateRadius α ε
  have hr₀_nonneg : 0 ≤ r₀ := surrogateRadius_nonneg α ε
  have hr₀_sq : r₀ ^ 2 = surrogateRadiusSq α ε := surrogateRadius_sq hα hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [Fin.sum_univ_two, binaryEquiprobable, binaryPerturbationPair]
  · intro u
    fin_cases u
    · change ⟪r₀ • WithLp.toLp 2 v, WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0
      rw [inner_smul_left, RCLike.conj_to_real, hv_orth, mul_zero]
    · change ⟪-(r₀ • WithLp.toLp 2 v), WithLp.toLp 2 (sqrtVec P_X)⟫_ℝ = 0
      rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, hv_orth, mul_zero, neg_zero]
  · intro u
    fin_cases u
    · change ‖r₀ • WithLp.toLp 2 v‖ ^ 2 = surrogateRadiusSq α ε
      rw [norm_smul, Real.norm_of_nonneg hr₀_nonneg, hv_norm, mul_one, hr₀_sq]
    · change ‖-(r₀ • WithLp.toLp 2 v)‖ ^ 2 = surrogateRadiusSq α ε
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hr₀_nonneg, hv_norm, mul_one, hr₀_sq]
  · rw [Fin.sum_univ_two]
    dsimp [binaryEquiprobable, binaryPerturbationPair, surrogateValue]
    rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg hr₀_nonneg, hv_W,
      mul_pow, hr₀_sq]
    ring

end SurrogateProblem

end Papers.arxiv_2610_13685

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bubel, Jochen Schmid, Maximilian
   Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz, "Cubature-based uncertainty
   estimation for nonlinear regression models", arXiv:2409.08756 (v1),
   https://arxiv.org/abs/2409.08756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08756.Models
public import Papers.arxiv_2409_08756.UncertaintyApproximation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Exact Least-Squares Estimator and Prediction Uncertainty (Lemma 1 & Corollary 2)

Formalization of Lemma 1 and Corollary 2 from Section 3.1 and Appendix A of Bubel et al.,
"Cubature-based uncertainty estimation for nonlinear regression models" (`arXiv:2409.08756v1`):

1. **Exact least-squares estimator
   (`lm:least-squares-estimator-toy-example-multivariate`,
   `\eqref{eq:multivariatetoymodelexactestimator}`–`\eqref{eq:estimated-quadratic-model}`)**:
   `quadLsEstimate`, `isUniqueLeastSquaresEstimate_quadModel`,
   `quadModel_quadLsEstimate_eq`, and noise-free consistency `quadLsEstimate_stackedModel`.
2. **Exact prediction uncertainty
   (`cor:exact-prediction-uncertainty-toy-example-multivariate`,
   `\eqref{eq:exact-expected-prediction-quadratic-model}`–
   `\eqref{eq:multivariateanalyticalmodelvariance}`)**:
   `exact_expectedPrediction_quadModel`, `exact_predictionUncertainty_quadModel`, and bias of the
   trained model prediction (`biased_quadModel_prediction_of_ne`).

## Main declarations

- `Papers.arxiv_2409_08756.quadLsEstimate`, `isUniqueLeastSquaresEstimate_quadModel`,
  `quadModel_quadLsEstimate_eq`, `quadLsEstimate_stackedModel`.
- `exact_expectedPrediction_quadModel`, `exact_predictionUncertainty_quadModel`,
  `biased_quadModel_prediction_of_ne`.

## Source correspondence

- `text.tex`, Section 3.1
  (`\eqref{eq:multivariatetoymodelexactestimator}`–
   `\eqref{eq:multivariateanalyticalmodelvariance}`).
- `appendix.tex`, Lemma 1 and Corollary 2.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2409_08756

/-! ### 1. Exact Least-Squares Estimator for the Generic Quadratic Model (Lemma 1) -/

/-- Closed-form least-squares estimator $\hat{\theta}_f(\tilde{x}, \tilde{y})$ for the generic
quadratic model on an orthogonal corner design
(`\eqref{eq:multivariatetoymodelexactestimator}`, `\eqref{eq:ls-estimator-quadratic-model}`). -/
def quadLsEstimate {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Fin (dx + 1) → ℝ :=
  Fin.cases
    ((1 / (n : ℝ)) * ∑ i : Fin n, y i -
      ∑ k : Fin dx, (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
        (∑ i : Fin n, xDesign i k * y i) ^ 2)
    (fun k ↦ (1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i)

/-- Coordinate `0` of `quadLsEstimate`. -/
@[simp]
theorem quadLsEstimate_zero {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    quadLsEstimate α β xDesign y 0 =
      (1 / (n : ℝ)) * ∑ i : Fin n, y i -
        ∑ k : Fin dx, (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (∑ i : Fin n, xDesign i k * y i) ^ 2 :=
  rfl

/-- Coordinate `k.succ` of `quadLsEstimate`. -/
@[simp]
theorem quadLsEstimate_succ {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin dx) :
    quadLsEstimate α β xDesign y k.succ =
      (1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i :=
  rfl

/-- Exact sum-of-squares decomposition of `sseLoss (quadModel α β) xDesign y θ` on an orthogonal
corner design:
$S_{\tilde{x}, \tilde{y}}(\theta) = n u_0(\theta)^2 + n \sum_k u_k(\theta)^2 + \sum_i r_i^2$. -/
theorem sseLoss_quadModel_orthogonal_decomp {n dx : ℕ} (hn : 0 < n) (α β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Fin (dx + 1) → ℝ) :
    let u0 : ℝ := θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) -
      (1 / (n : ℝ)) * ∑ i : Fin n, y i
    let u : Fin dx → ℝ := fun k ↦ α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i
    let r : Fin n → ℝ := fun i ↦
      (1 / (n : ℝ)) * ∑ j : Fin n, y j +
        ∑ k : Fin dx, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * y j) * xDesign i k - y i
    sseLoss (quadModel α β) xDesign y θ =
      (n : ℝ) * u0 ^ 2 + (n : ℝ) * ∑ k : Fin dx, u k ^ 2 + ∑ i : Fin n, r i ^ 2 := by
  intro u0 u r
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpoint : ∀ i : Fin n,
      quadModel α β (xDesign i) θ - y i = (u0 + ∑ k : Fin dx, u k * xDesign i k) + r i := by
    intro i
    simp only [quadModel_apply, hxD.sq_eq_one i, mul_one, u0, u, r, sub_mul, Finset.sum_sub_distrib]
    ring
  have hr_sum : ∑ i : Fin n, r i = 0 := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
    have hzero : ∀ k : Fin dx,
        ∑ i : Fin n, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * y j) * xDesign i k = 0 := by
      intro k
      rw [← Finset.mul_sum, hxD.2.1 k, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hxr_sum : ∀ k : Fin dx, ∑ i : Fin n, xDesign i k * r i = 0 := by
    intro k
    simp only [r, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hxD.2.1 k, zero_mul, zero_add]
    have hdist : ∀ i : Fin n,
        xDesign i k * ∑ l : Fin dx, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * y j) *
          xDesign i l =
        ∑ l : Fin dx, xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * y j) *
          xDesign i l) := fun i ↦ Finset.mul_sum _ _ _
    simp_rw [hdist]
    rw [Finset.sum_comm]
    have horth : ∀ l : Fin dx,
        ∑ i : Fin n, xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * y j) *
          xDesign i l) =
          if k = l then ∑ j : Fin n, xDesign j k * y j else 0 := by
      intro l
      have hterm : ∀ i : Fin n,
          xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * y j) * xDesign i l) =
            ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * y j) * (xDesign i k * xDesign i l) :=
        fun i ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, hxD.2.2 k l]
      split_ifs with hkl
      · subst hkl
        field_simp
      · ring
    simp only [horth]
    rw [Finset.sum_ite_eq]
    simp
  have horth_cross :
      ∑ i : Fin n, (u0 + ∑ k : Fin dx, u k * xDesign i k) * r i = 0 := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hr_sum, mul_zero, zero_add,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : ∀ i : Fin n, u k * xDesign i k * r i = u k * (xDesign i k * r i) := fun _ ↦ by ring
    simp_rw [this, ← Finset.mul_sum, hxr_sum k, mul_zero]
  have hquad_norm :
      ∑ i : Fin n, (u0 + ∑ k : Fin dx, u k * xDesign i k) ^ 2 =
        (n : ℝ) * u0 ^ 2 + (n : ℝ) * ∑ k : Fin dx, u k ^ 2 := by
    have hsq : ∀ i : Fin n,
        (u0 + ∑ k : Fin dx, u k * xDesign i k) ^ 2 =
          u0 ^ 2 + 2 * u0 * ∑ k : Fin dx, u k * xDesign i k +
            ∑ k : Fin dx, ∑ l : Fin dx, u k * u l * (xDesign i k * xDesign i l) := by
      intro i
      have hsq_sum : (∑ k : Fin dx, u k * xDesign i k) ^ 2 =
          ∑ k : Fin dx, ∑ l : Fin dx, u k * u l * (xDesign i k * xDesign i l) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [add_sq, hsq_sum]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hlin0 : ∑ i : Fin n, ∑ k : Fin dx, u k * xDesign i k = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.mul_sum, hxD.2.1 k, mul_zero]
    rw [hlin0, mul_zero, add_zero, add_right_inj]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin dx,
        ∑ i : Fin n, u k * u l * (xDesign i k * xDesign i l) =
          if k = l then (n : ℝ) * u k ^ 2 else 0 := by
      intro l
      rw [← Finset.mul_sum, hxD.2.2 k l]
      split_ifs with hkl
      · subst hkl; ring
      · ring
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sseLoss_def]
  have hrewrite : ∀ i : Fin n,
      (y i - quadModel α β (xDesign i) θ) ^ 2 =
        (u0 + ∑ k : Fin dx, u k * xDesign i k) ^ 2 +
          2 * (u0 + ∑ k : Fin dx, u k * xDesign i k) * r i + r i ^ 2 := by
    intro i
    have hneg : y i - quadModel α β (xDesign i) θ = -(quadModel α β (xDesign i) θ - y i) := by ring
    rw [hneg, neg_sq, hpoint i]
    ring
  have h2cross :
      ∑ i : Fin n, 2 * (u0 + ∑ k : Fin dx, u k * xDesign i k) * r i = 0 := by
    have : ∀ i : Fin n, 2 * (u0 + ∑ k : Fin dx, u k * xDesign i k) * r i =
        2 * ((u0 + ∑ k : Fin dx, u k * xDesign i k) * r i) := fun _ ↦ by ring
    simp_rw [this, ← Finset.mul_sum, horth_cross, mul_zero]
  simp_rw [hrewrite, Finset.sum_add_distrib]
  rw [h2cross, hquad_norm]
  ring

/-- **Lemma 1 (Part I)**: On an orthogonal corner design with `0 < n` and nonzero linear
coefficients `α k ≠ 0`, `quadLsEstimate α β xDesign y` is the unique global least-squares
estimator for `quadModel α β` (`lm:least-squares-estimator-toy-example-multivariate`). -/
theorem isUniqueLeastSquaresEstimate_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsUniqueLeastSquaresEstimate (quadModel α β) xDesign y (quadLsEstimate α β xDesign y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set θhat := quadLsEstimate α β xDesign y
  have hu_hat : ∀ k : Fin dx,
      α k * θhat k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i = 0 := by
    intro k
    have hαk := hα k
    simp only [θhat, quadLsEstimate_succ]
    field_simp
    ring
  have hu0_hat :
      θhat 0 + ∑ k : Fin dx, β k * (θhat k.succ ^ 2 / 2) -
        (1 / (n : ℝ)) * ∑ i : Fin n, y i = 0 := by
    simp only [θhat, quadLsEstimate_zero, quadLsEstimate_succ]
    have hterm : ∀ k : Fin dx,
        β k * (((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i) ^ 2 / 2) =
          (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) * (∑ i : Fin n, xDesign i k * y i) ^ 2 := by
      intro k
      have hαk := hα k
      field_simp
    simp_rw [hterm]
    ring
  have hsse_hat :
      sseLoss (quadModel α β) xDesign y θhat =
        ∑ i : Fin n, ((1 / (n : ℝ)) * ∑ j : Fin n, y j +
          ∑ k : Fin dx,
            ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * y j) * xDesign i k - y i) ^ 2 := by
    rw [sseLoss_quadModel_orthogonal_decomp hn α β hxD y θhat]
    simp only [hu0_hat, hu_hat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  refine ⟨?_, fun θ hle ↦ ?_⟩
  · intro θ
    rw [sseLoss_quadModel_orthogonal_decomp hn α β hxD y θ, hsse_hat]
    have hnonneg :
        0 ≤ (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) -
          (1 / (n : ℝ)) * ∑ i : Fin n, y i) ^ 2 +
          (n : ℝ) * ∑ k : Fin dx,
            (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) ^ 2 := by
      positivity
    linarith
  · have hle' : sseLoss (quadModel α β) xDesign y θ ≤ sseLoss (quadModel α β) xDesign y θhat :=
      hle θhat
    rw [sseLoss_quadModel_orthogonal_decomp hn α β hxD y θ, hsse_hat] at hle'
    have h1 :
        (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) -
          (1 / (n : ℝ)) * ∑ i : Fin n, y i) ^ 2 ≤ 0 := by
      have : 0 ≤ (n : ℝ) * ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) ^ 2 := by positivity
      linarith
    have h2 :
        (n : ℝ) * ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) ^ 2 ≤ 0 := by
      have : 0 ≤ (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) -
          (1 / (n : ℝ)) * ∑ i : Fin n, y i) ^ 2 := by positivity
      linarith
    have hu0 :
        θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) - (1 / (n : ℝ)) * ∑ i : Fin n, y i = 0 := by
      have hsq : (θ 0 + ∑ k : Fin dx, β k * (θ k.succ ^ 2 / 2) -
          (1 / (n : ℝ)) * ∑ i : Fin n, y i) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h1 hn_pos
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hu : ∀ k : Fin dx,
        α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i = 0 := by
      have hsum : ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h2 hn_pos
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
        (le_antisymm hsum (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
      intro k
      exact sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
    have hsucc_eq : ∀ k : Fin dx, θ k.succ = θhat k.succ := by
      intro k
      have hαk := hα k
      have hk := hu k
      simp only [θhat, quadLsEstimate_succ]
      apply mul_left_cancel₀ hαk
      linarith [show α k * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i) =
        (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i by field_simp]
    ext j
    refine Fin.cases ?_ (fun k ↦ hsucc_eq k) j
    simp_rw [hsucc_eq] at hu0
    linarith

/-- **Lemma 1 (Part II)**: Explicit formula for the estimated quadratic model
$f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}))$ (`\eqref{eq:estimated-quadratic-model}`). -/
theorem quadModel_quadLsEstimate_eq {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (y : EuclideanSpace ℝ (Fin n)) (x : Fin dx → ℝ) :
    quadModel α β x (quadLsEstimate α β xDesign y) =
      (1 / (n : ℝ)) * ∑ i : Fin n, y i +
        ∑ k : Fin dx, ((1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) * x k +
        ∑ k : Fin dx, (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (∑ i : Fin n, xDesign i k * y i) ^ 2 * (x k ^ 2 - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [quadModel_apply, quadLsEstimate_zero, quadLsEstimate_succ]
  have h1 : ∀ k : Fin dx,
      α k * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i) * x k =
        ((1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * y i) * x k := by
    intro k
    have hαk := hα k
    field_simp
  have h2 : ∀ k : Fin dx,
      β k * (((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i) ^ 2 / 2) * x k ^ 2 -
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) * (∑ i : Fin n, xDesign i k * y i) ^ 2 =
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (∑ i : Fin n, xDesign i k * y i) ^ 2 * (x k ^ 2 - 1) := by
    intro k
    have hαk := hα k
    field_simp
  simp_rw [h1]
  have hsub :
      ∑ k : Fin dx, β k * (((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * y i) ^ 2 / 2) *
          x k ^ 2 -
        ∑ k : Fin dx, (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) * (∑ i : Fin n, xDesign i k * y i) ^ 2 =
      ∑ k : Fin dx, (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
        (∑ i : Fin n, xDesign i k * y i) ^ 2 * (x k ^ 2 - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h2 k
  linarith

/-- Noise-free consistency (`\eqref{eq:hat-theta-equals-true-theta}`):
$\hat{\theta}_f(\tilde{x}, \tilde{f}(\tilde{x}, \theta^*)) = \theta^*$. -/
theorem quadLsEstimate_stackedModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) :
    quadLsEstimate α β xDesign (stackedModel (quadModel α β) xDesign θStar) = θStar := by
  have huniq := isUniqueLeastSquaresEstimate_quadModel hn hα β hxD
    (stackedModel (quadModel α β) xDesign θStar)
  refine (huniq.2 θStar ?_).symm
  intro θ
  have h0 :
      sseLoss (quadModel α β) xDesign (stackedModel (quadModel α β) xDesign θStar) θStar = 0 := by
    rw [sseLoss_def]
    simp
  rw [h0]
  exact sseLoss_nonneg _ _ _ _

/-! ### 2. Exact Expected Prediction and Prediction Uncertainty (Corollary 2) -/

/-- Exact perturbation expansion (`\eqref{eq:exact-prediction-uncertainty-step3.1}`) of
$f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}^* + z))$ as a quadratic polynomial in the noise
$z \in \mathbb{R}^n$:
$f(x, \theta^*) + A(z) + B(x, z) + C(x, z)$. -/
theorem quadModel_quadLsEstimate_add_eq {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    quadModel α β x
      (quadLsEstimate α β xDesign (stackedModel (quadModel α β) xDesign θStar + z)) =
      quadModel α β x θStar +
        ((1 / (n : ℝ)) * ∑ i : Fin n, z i) +
        ((1 / (n : ℝ)) * ∑ k : Fin dx,
          (∑ i : Fin n, xDesign i k * z i) *
            (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ)) +
        ((1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
          (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set yStar := stackedModel (quadModel α β) xDesign θStar
  have hfStar : quadModel α β x θStar =
      quadModel α β x (quadLsEstimate α β xDesign yStar) := by
    rw [quadLsEstimate_stackedModel hn hα β hxD θStar]
  have hxyStar : ∀ k : Fin dx,
      ∑ i : Fin n, xDesign i k * yStar i = α k * (n : ℝ) * θStar k.succ := by
    intro k
    have hαk := hα k
    have hcoord := congrFun (quadLsEstimate_stackedModel hn hα β hxD θStar) k.succ
    simp only [quadLsEstimate_succ] at hcoord
    calc
      ∑ i : Fin n, xDesign i k * yStar i
          = (α k * (n : ℝ)) * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * yStar i) := by
            field_simp
      _ = α k * (n : ℝ) * θStar k.succ := by rw [hcoord]
  rw [hfStar, quadModel_quadLsEstimate_eq hn hα β xDesign (yStar + z) x,
    quadModel_quadLsEstimate_eq hn hα β xDesign yStar x]
  have hsum_y : ∑ i : Fin n, (yStar + z) i = (∑ i : Fin n, yStar i) + ∑ i : Fin n, z i := by
    simp [Finset.sum_add_distrib]
  have hsum_xy : ∀ k : Fin dx,
      ∑ i : Fin n, xDesign i k * (yStar + z) i =
        (∑ i : Fin n, xDesign i k * yStar i) + ∑ i : Fin n, xDesign i k * z i := by
    intro k
    simp [mul_add, Finset.sum_add_distrib]
  simp_rw [hsum_y, hsum_xy, hxyStar]
  have hquad_term : ∀ k : Fin dx,
      (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
        (α k * (n : ℝ) * θStar k.succ + ∑ i : Fin n, xDesign i k * z i) ^ 2 * (x k ^ 2 - 1) -
      (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
        (α k * (n : ℝ) * θStar k.succ) ^ 2 * (x k ^ 2 - 1) =
      (1 / (n : ℝ)) * ((∑ i : Fin n, xDesign i k * z i) *
        ((β k / α k) * (x k ^ 2 - 1) * θStar k.succ)) +
      (1 / (2 * (n : ℝ) ^ 2)) *
        ((∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1))) := by
    intro k
    have hαk := hα k
    field_simp
    ring
  have hquad_sum :
      ∑ k : Fin dx,
        ((β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (α k * (n : ℝ) * θStar k.succ + ∑ i : Fin n, xDesign i k * z i) ^ 2 * (x k ^ 2 - 1) -
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (α k * (n : ℝ) * θStar k.succ) ^ 2 * (x k ^ 2 - 1)) =
      (1 / (n : ℝ)) * ∑ k : Fin dx,
        (∑ i : Fin n, xDesign i k * z i) * ((β k / α k) * (x k ^ 2 - 1) * θStar k.succ) +
      (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
        (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) := by
    simp_rw [hquad_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin_split :
      ∑ k : Fin dx,
        ((1 / (n : ℝ)) * (α k * (n : ℝ) * θStar k.succ + ∑ i : Fin n, xDesign i k * z i)) * x k =
      ∑ k : Fin dx, ((1 / (n : ℝ)) * (α k * (n : ℝ) * θStar k.succ)) * x k +
        (1 / (n : ℝ)) * ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) * x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad_split :
      ∑ k : Fin dx,
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (α k * (n : ℝ) * θStar k.succ + ∑ i : Fin n, xDesign i k * z i) ^ 2 * (x k ^ 2 - 1) =
      ∑ k : Fin dx,
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) * (α k * (n : ℝ) * θStar k.succ) ^ 2 * (x k ^ 2 - 1) +
      ∑ k : Fin dx,
        ((β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (α k * (n : ℝ) * θStar k.succ + ∑ i : Fin n, xDesign i k * z i) ^ 2 * (x k ^ 2 - 1) -
        (β k / (2 * α k ^ 2 * (n : ℝ) ^ 2)) *
          (α k * (n : ℝ) * θStar k.succ) ^ 2 * (x k ^ 2 - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hB_combine :
      (1 / (n : ℝ)) * ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) * x k +
        (1 / (n : ℝ)) * ∑ k : Fin dx,
          (∑ i : Fin n, xDesign i k * z i) * ((β k / α k) * (x k ^ 2 - 1) * θStar k.succ) =
      (1 / (n : ℝ)) * ∑ k : Fin dx,
        (∑ i : Fin n, xDesign i k * z i) * (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h1_split : (1 / (n : ℝ)) * ((∑ i : Fin n, yStar i) + ∑ i : Fin n, z i) =
      (1 / (n : ℝ)) * ∑ i : Fin n, yStar i + (1 / (n : ℝ)) * ∑ i : Fin n, z i := by ring
  rw [h1_split, hlin_split, hquad_split, hquad_sum, ← hB_combine]
  ring

private lemma integral_coord_isotropicGaussian {n : ℕ} (σ : ℝ) (i : Fin n) :
    (∫ z : EuclideanSpace ℝ (Fin n), z i ∂
      (Quadrature.isotropicGaussianMeasure (Fin n) σ)) = 0 := by
  have hprod : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
      fun z ↦ ∏ m : Fin n, z m ^ (Pi.single i 1 : Fin n → ℕ) m := by
    ext z
    rw [Finset.prod_eq_single i]
    · simp
    · intro m _ hm; simp [Pi.single_eq_of_ne hm]
    · intro ha; exact absurd (Finset.mem_univ i) ha
  have hodd : Odd (∑ m : Fin n, (Pi.single i 1 : Fin n → ℕ) m) := by simp
  rw [hprod]
  exact Quadrature.integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd σ _ hodd

private lemma integral_coord_sum_sq_isotropicGaussian {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) :
    (∫ z : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, w i * z i) ^ 2 ∂
      (Quadrature.isotropicGaussianMeasure (Fin n) σ)) =
      σ ^ 2 * ∑ i : Fin n, w i ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm w
  have hinner : (fun z : EuclideanSpace ℝ (Fin n) ↦ (∑ i : Fin n, w i * z i) ^ 2) =
      fun z ↦ ⟪z, u⟫_ℝ ^ 2 := by
    ext z
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, u,
      WithLp.equiv_symm_apply]
  rw [hinner, Quadrature.integral_inner_sq_isotropicGaussianMeasure σ u,
    EuclideanSpace.real_norm_sq_eq]
  simp [u, sq]

private lemma integral_odd_linear_prod_isotropicGaussian {n : ℕ} (σ : ℝ)
    (w₁ w₂ w₃ : Fin n → ℝ) :
    (∫ z : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, w₁ i * z i) * (∑ j : Fin n, w₂ j * z j) * (∑ r : Fin n, w₃ r * z r) ∂
      (Quadrature.isotropicGaussianMeasure (Fin n) σ)) = 0 := by
  let idx : Fin n → Fin n → Fin n → (Fin n → ℕ) :=
    fun i j r m ↦ (Pi.single i 1 : Fin n → ℕ) m + (Pi.single j 1 : Fin n → ℕ) m +
      (Pi.single r 1 : Fin n → ℕ) m
  have heval : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, w₁ i * z i) * (∑ j : Fin n, w₂ j * z j) * (∑ r : Fin n, w₃ r * z r)) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
        (w₁ i * w₂ j * w₃ r) * (∏ m : Fin n, z m ^ (idx i j r m)) := by
    ext z
    calc ((∑ i : Fin n, w₁ i * z i) * ∑ j : Fin n, w₂ j * z j) * ∑ r : Fin n, w₃ r * z r
        = (∑ i : Fin n, (w₁ i * z i) * ∑ j : Fin n, w₂ j * z j) * ∑ r : Fin n, w₃ r * z r := by
          rw [Finset.sum_mul]
      _ = (∑ i : Fin n, ∑ j : Fin n, (w₁ i * z i) * (w₂ j * z j)) * ∑ r : Fin n, w₃ r * z r := by
          simp only [Finset.mul_sum]
      _ = ∑ i : Fin n, (∑ j : Fin n, (w₁ i * z i) * (w₂ j * z j)) * ∑ r : Fin n, w₃ r * z r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, ((w₁ i * z i) * (w₂ j * z j)) * ∑ r : Fin n, w₃ r * z r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
            (w₁ i * w₂ j * w₃ r) * (∏ m : Fin n, z m ^ (idx i j r m)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hprod : ∏ m : Fin n, z m ^ (idx i j r m) = z i * z j * z r := by
            simp only [idx, pow_add, Finset.prod_mul_distrib]
            have hs : ∀ a : Fin n, ∏ m : Fin n, z m ^ (Pi.single a 1 : Fin n → ℕ) m = z a := by
              intro a
              rw [Finset.prod_eq_single a]
              · simp
              · intro b _ hb; simp [Pi.single_eq_of_ne hb]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [hs i, hs j, hs r]
          rw [hprod]
          ring
  have hint : ∀ i j r : Fin n,
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (w₁ i * w₂ j * w₃ r) * ∏ m : Fin n, z m ^ (idx i j r m))
        (Quadrature.isotropicGaussianMeasure (Fin n) σ) := by
    intro i j r
    let Q : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C (w₁ i * w₂ j * w₃ r) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (idx i j r)) 1
    have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (w₁ i * w₂ j * w₃ r) * ∏ m : Fin n, z m ^ (idx i j r m)) =
        fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by
      ext z
      simp [Q, MvPolynomial.eval_monomial]
    rw [hQ]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
  rw [heval, integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ hint i j r)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ hint i j r)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun r _ ↦ hint i j r)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [integral_const_mul]
  have hodd : Odd (∑ m : Fin n, idx i j r m) := by
    simp only [idx, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
    decide
  rw [Quadrature.integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd σ _ hodd, mul_zero]

private lemma integral_corner_prod_four_isotropicGaussian {n dx : ℕ} (σ : ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (k l : Fin dx) :
    (∫ z : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, xDesign i k * z i) ^ 2 * (∑ r : Fin n, xDesign r l * z r) ^ 2 ∂
      (Quadrature.isotropicGaussianMeasure (Fin n) σ)) =
      σ ^ 4 * ((n : ℝ) ^ 2 + if k = l then 2 * (n : ℝ) ^ 2 else 0) := by
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  have hint4 : ∀ i j r s : Fin n,
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s)) γ := by
    intro i j r s
    let Q : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C (xDesign i k * xDesign j k * xDesign r l * xDesign s l) *
        (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X r * MvPolynomial.X s)
    have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s)) =
        fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by
      ext z; simp [Q]
    rw [hQ]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
  have hexpand : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (∑ i : Fin n, xDesign i k * z i) ^ 2 * (∑ r : Fin n, xDesign r l * z r) ^ 2) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s) := by
    ext z
    rw [sq, sq]
    calc ((∑ i : Fin n, xDesign i k * z i) * ∑ j : Fin n, xDesign j k * z j) *
          ((∑ r : Fin n, xDesign r l * z r) * ∑ s : Fin n, xDesign s l * z s)
        = (∑ i : Fin n, ∑ j : Fin n, (xDesign i k * z i) * (xDesign j k * z j)) *
            ((∑ r : Fin n, xDesign r l * z r) * ∑ s : Fin n, xDesign s l * z s) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (∑ i : Fin n, ∑ j : Fin n, (xDesign i k * z i) * (xDesign j k * z j)) *
            (∑ r : Fin n, ∑ s : Fin n, (xDesign r l * z r) * (xDesign s l * z s)) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((xDesign i k * z i) * (xDesign j k * z j)) *
              (∑ r : Fin n, ∑ s : Fin n, (xDesign r l * z r) * (xDesign s l * z s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexpand]
  have hint_s : ∀ i j r : Fin n,
      (∫ z, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s) ∂γ) =
      ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) *
          ((if i = j then σ ^ 2 else 0) * (if r = s then σ ^ 2 else 0) +
           (if i = r then σ ^ 2 else 0) * (if j = s then σ ^ 2 else 0) +
           (if i = s then σ ^ 2 else 0) * (if j = r then σ ^ 2 else 0)) := by
    intro i j r
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint4 i j r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, Quadrature.integral_coord_mul_four_isotropicGaussianMeasure σ]
  have hint_r : ∀ i j : Fin n,
      (∫ z, ∑ r : Fin n, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s) ∂γ) =
      ∑ r : Fin n, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) *
          ((if i = j then σ ^ 2 else 0) * (if r = s then σ ^ 2 else 0) +
           (if i = r then σ ^ 2 else 0) * (if j = s then σ ^ 2 else 0) +
           (if i = s then σ ^ 2 else 0) * (if j = r then σ ^ 2 else 0)) := by
    intro i j
    rw [integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint4 i j r s]
    exact Finset.sum_congr rfl fun r _ ↦ hint_s i j r
  have hint_j : ∀ i : Fin n,
      (∫ z, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) * (z i * z j * z r * z s) ∂γ) =
      ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (xDesign i k * xDesign j k * xDesign r l * xDesign s l) *
          ((if i = j then σ ^ 2 else 0) * (if r = s then σ ^ 2 else 0) +
           (if i = r then σ ^ 2 else 0) * (if j = s then σ ^ 2 else 0) +
           (if i = s then σ ^ 2 else 0) * (if j = r then σ ^ 2 else 0)) := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun s _ ↦ hint4 i j r s]
    exact Finset.sum_congr rfl fun j _ ↦ hint_r i j
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun s _ ↦ hint4 i j r s]
  simp_rw [hint_j]
  have hsplit : ∀ i j r s : Fin n,
      (xDesign i k * xDesign j k * xDesign r l * xDesign s l) *
        ((if i = j then σ ^ 2 else 0) * (if r = s then σ ^ 2 else 0) +
         (if i = r then σ ^ 2 else 0) * (if j = s then σ ^ 2 else 0) +
         (if i = s then σ ^ 2 else 0) * (if j = r then σ ^ 2 else 0)) =
      σ ^ 4 * ((if i = j then xDesign i k * xDesign j k else 0) *
                 (if r = s then xDesign r l * xDesign s l else 0) +
               (if i = r then xDesign i k * xDesign r l else 0) *
                 (if j = s then xDesign j k * xDesign s l else 0) +
               (if i = s then xDesign i k * xDesign s l else 0) *
                 (if j = r then xDesign j k * xDesign r l else 0)) := by
    intro i j r s
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
      (if i = j then xDesign i k * xDesign j k else 0) *
        (if r = s then xDesign r l * xDesign s l else 0) = (n : ℝ) ^ 2 := by
    have hdiag : ∀ m : Fin dx,
        ∑ a : Fin n, ∑ b : Fin n, (if a = b then xDesign a m * xDesign b m else 0) = (n : ℝ) := by
      intro m
      simp [← sq, hxD.sq_eq_one]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hdiag]
    ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
      (if i = r then xDesign i k * xDesign r l else 0) *
        (if j = s then xDesign j k * xDesign s l else 0) =
      if k = l then (n : ℝ) ^ 2 else 0 := by
    have hinner_s : ∀ i j r : Fin n,
        ∑ s : Fin n, (if i = r then xDesign i k * xDesign r l else 0) *
          (if j = s then xDesign j k * xDesign s l else 0) =
        (if i = r then xDesign i k * xDesign r l else 0) * (xDesign j k * xDesign j l) := by
      intro i j r
      rw [← Finset.mul_sum, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hinner_s, ← Finset.sum_mul, ← Finset.mul_sum, hxD.2.2 k l]
    have hinner_r : ∀ i : Fin n,
        ∑ r : Fin n, (if i = r then xDesign i k * xDesign r l else 0) =
          xDesign i k * xDesign i l := by
      intro i
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hinner_r, ← Finset.sum_mul, hxD.2.2 k l]
    split_ifs <;> ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
      (if i = s then xDesign i k * xDesign s l else 0) *
        (if j = r then xDesign j k * xDesign r l else 0) =
      if k = l then (n : ℝ) ^ 2 else 0 := by
    have hinner_s : ∀ i j r : Fin n,
        ∑ s : Fin n, (if i = s then xDesign i k * xDesign s l else 0) *
          (if j = r then xDesign j k * xDesign r l else 0) =
        (xDesign i k * xDesign i l) * (if j = r then xDesign j k * xDesign r l else 0) := by
      intro i j r
      rw [← Finset.sum_mul, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hinner_s, ← Finset.mul_sum]
    have hinner_r : ∀ j : Fin n,
        ∑ r : Fin n, (if j = r then xDesign j k * xDesign r l else 0) =
          xDesign j k * xDesign j l := by
      intro j
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hinner_r, ← Finset.sum_mul, hxD.2.2 k l]
    split_ifs <;> ring
  rw [h1, h2, h3]
  split_ifs <;> ring

/-- **Corollary 2 (Part I)**: Exact closed-form expected prediction
$\mu_{\tilde{x}}(x) = f(x, \theta^*) +
\frac{\sigma^2}{2n} \sum_{k=1}^{d_x} \frac{\beta_k}{\alpha_k^2}(x_k^2 - 1)$
(`\eqref{eq:exact-expected-prediction-quadratic-model}`). -/
theorem exact_expectedPrediction_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (σ : ℝ) (x : Fin dx → ℝ) :
    expectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x =
      quadModel α β x θStar +
        (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  let f0 := quadModel α β x θStar
  let A : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (1 / (n : ℝ)) * ∑ k : Fin dx,
      (∑ i : Fin n, xDesign i k * z i) * (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ)
  let C : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
      (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1))
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ f0) γ := integrable_const f0
  have hint_coord : ∀ i : Fin n, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) γ := by
    intro i
    let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.X i
    have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
        fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by ext z; simp [Q]
    rw [hQ]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
  have hint_A : Integrable A γ :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i) _
  have hint_B : Integrable B γ := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun k _ ↦ ?_) _
    exact Integrable.mul_const (integrable_finsetSum Finset.univ fun i _ ↦
      (hint_coord i).const_mul _) _
  have hint_C : Integrable C γ := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun k _ ↦ ?_) _
    refine Integrable.mul_const ?_ _
    let Q : MvPolynomial (Fin n) ℝ :=
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2
    have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦ (∑ i : Fin n, xDesign i k * z i) ^ 2) =
        fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by ext z; simp [Q]
    rw [hQ]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
  have hA0 : (∫ z : EuclideanSpace ℝ (Fin n), A z ∂γ) = 0 := by
    change (∫ z : EuclideanSpace ℝ (Fin n), (1 / (n : ℝ)) * ∑ i : Fin n, z i ∂γ) = 0
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i,
      Finset.sum_eq_zero fun i _ ↦ integral_coord_isotropicGaussian σ i, mul_zero]
  have hB0 : (∫ z : EuclideanSpace ℝ (Fin n), B z ∂γ) = 0 := by
    change (∫ z : EuclideanSpace ℝ (Fin n), (1 / (n : ℝ)) * ∑ k : Fin dx,
      (∑ i : Fin n, xDesign i k * z i) *
        (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) ∂γ) = 0
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      Integrable.mul_const (integrable_finsetSum Finset.univ fun i _ ↦
        (hint_coord i).const_mul _) _]
    have hk0 : ∀ k : Fin dx,
        (∫ z : EuclideanSpace ℝ (Fin n),
          (∑ i : Fin n, xDesign i k * z i) *
            (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) ∂γ) = 0 := by
      intro k
      rw [integral_mul_const, integral_finsetSum Finset.univ fun i _ ↦ (hint_coord i).const_mul _]
      have hi0 : ∀ i : Fin n,
          (∫ z : EuclideanSpace ℝ (Fin n), xDesign i k * z i ∂γ) = 0 := by
        intro i
        rw [integral_const_mul, integral_coord_isotropicGaussian σ i, mul_zero]
      simp_rw [hi0, Finset.sum_const_zero, zero_mul]
    simp_rw [hk0, Finset.sum_const_zero, mul_zero]
  have hC_val : (∫ z : EuclideanSpace ℝ (Fin n), C z ∂γ) =
      (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) := by
    have hint_k : ∀ k : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1))) γ := by
      intro k
      refine Integrable.mul_const ?_ _
      let Q : MvPolynomial (Fin n) ℝ :=
        (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2
      have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦ (∑ i : Fin n, xDesign i k * z i) ^ 2) =
          fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by ext z; simp [Q]
      rw [hQ]
      exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
    change (∫ z : EuclideanSpace ℝ (Fin n),
        (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
          (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) ∂γ) = _
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
    have hterm : ∀ k : Fin dx,
        (∫ z : EuclideanSpace ℝ (Fin n),
          (∑ i : Fin n, xDesign i k * z i) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) ∂γ) =
        (σ ^ 2 * (n : ℝ)) * ((β k / α k ^ 2) * (x k ^ 2 - 1)) := by
      intro k
      rw [integral_mul_const, integral_coord_sum_sq_isotropicGaussian σ (fun i ↦ xDesign i k)]
      simp only [hxD.sq_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp
  rw [expectedPrediction_def]
  change (∫ z : EuclideanSpace ℝ (Fin n),
      quadModel α β x (quadLsEstimate α β xDesign
        (stackedModel (quadModel α β) xDesign θStar + z)) ∂γ) = _
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
      quadModel α β x (quadLsEstimate α β xDesign
        (stackedModel (quadModel α β) xDesign θStar + z))) =
      fun z ↦ ((f0 + A z) + B z) + C z := by
    ext z
    exact quadModel_quadLsEstimate_add_eq hn hα β hxD θStar x z
  have hint_f0A : Integrable (fun z ↦ f0 + A z) γ := hint_const.add hint_A
  have hint_f0AB : Integrable (fun z ↦ (f0 + A z) + B z) γ := hint_f0A.add hint_B
  have h1 : (∫ z, ((f0 + A z) + B z) + C z ∂γ) =
      (∫ z, (f0 + A z) + B z ∂γ) + ∫ z, C z ∂γ :=
    integral_add hint_f0AB hint_C
  have h2 : (∫ z, (f0 + A z) + B z ∂γ) =
      (∫ z, f0 + A z ∂γ) + ∫ z, B z ∂γ :=
    integral_add hint_f0A hint_B
  have h3 : (∫ z, f0 + A z ∂γ) = (∫ z, f0 ∂γ) + ∫ z, A z ∂γ :=
    integral_add hint_const hint_A
  rw [hfun, h1, h2, h3, integral_const, probReal_univ, one_smul, hA0, hB0, hC_val]
  ring

/-- **Corollary 2 (Part II)**: Exact closed-form prediction uncertainty
$V_{\tilde{x}}(x) = \frac{\sigma^2}{n}\left(1 + \sum_{k=1}^{d_x}
\left(x_k + \frac{\beta_k}{\alpha_k}(x_k^2 - 1)\theta^*_k\right)^2\right)
+ \frac{\sigma^4}{2n^2}\sum_{k=1}^{d_x} \frac{\beta_k^2}{\alpha_k^4}(x_k^2 - 1)^2$
(`\eqref{eq:multivariateanalyticalmodelvariance}`,
`\eqref{eq:exact-prediction-uncertainty-quadratic-model}`). -/
theorem exact_predictionUncertainty_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (σ : ℝ) (x : Fin dx → ℝ) :
    predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x =
      (σ ^ 2 / (n : ℝ)) *
        (1 + ∑ k : Fin dx, (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) ^ 2) +
      (σ ^ 4 / (2 * (n : ℝ) ^ 2)) *
        ∑ k : Fin dx, (β k ^ 2 / α k ^ 4) * (x k ^ 2 - 1) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  let b : Fin dx → ℝ := fun k ↦ x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ
  let c : Fin dx → ℝ := fun k ↦ (β k / α k ^ 2) * (x k ^ 2 - 1)
  let A : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (1 / (n : ℝ)) * ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) * b k
  let C : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) ^ 2 * c k
  let d : ℝ := (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, c k
  have hpoly : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : MvPolynomial (Fin n) ℝ),
      (∀ z, f z = MvPolynomial.eval (fun m ↦ z m) P) → Integrable f γ := by
    intro f P hP
    rw [show f = fun z ↦ MvPolynomial.eval (fun m ↦ z m) P from funext hP]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ P
  have hint_coord : ∀ i : Fin n, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) γ :=
    fun i ↦ hpoly _ (MvPolynomial.X i) fun z ↦ by simp
  let PA : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (1 / (n : ℝ)) * ∑ i : Fin n, MvPolynomial.X i
  let PB : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (1 / (n : ℝ)) * ∑ k : Fin dx,
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) * MvPolynomial.C (b k)
  let PC : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2 * MvPolynomial.C (c k)
  have hPA : ∀ z, A z = MvPolynomial.eval (fun m ↦ z m) PA := by intro z; simp [A, PA]
  have hPB : ∀ z, B z = MvPolynomial.eval (fun m ↦ z m) PB := by intro z; simp [B, PB]
  have hPC : ∀ z, C z = MvPolynomial.eval (fun m ↦ z m) PC := by intro z; simp [C, PC]
  have hint_A2 : Integrable (fun z ↦ A z ^ 2) γ :=
    hpoly _ (PA ^ 2) fun z ↦ by simp [hPA z]
  have hint_B2 : Integrable (fun z ↦ B z ^ 2) γ :=
    hpoly _ (PB ^ 2) fun z ↦ by simp [hPB z]
  have hint_C2 : Integrable (fun z ↦ C z ^ 2) γ :=
    hpoly _ (PC ^ 2) fun z ↦ by simp [hPC z]
  have hint_d2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ d ^ 2) γ := integrable_const _
  have hint_AB : Integrable (fun z ↦ 2 * (A z * B z)) γ :=
    hpoly _ (2 * (PA * PB)) fun z ↦ by simp [hPA z, hPB z]
  have hint_AC : Integrable (fun z ↦ 2 * (A z * C z)) γ :=
    hpoly _ (2 * (PA * PC)) fun z ↦ by simp [hPA z, hPC z]
  have hint_Ad : Integrable (fun z ↦ 2 * (A z * d)) γ :=
    hpoly _ (2 * (PA * MvPolynomial.C d)) fun z ↦ by simp [hPA z]
  have hint_BC : Integrable (fun z ↦ 2 * (B z * C z)) γ :=
    hpoly _ (2 * (PB * PC)) fun z ↦ by simp [hPB z, hPC z]
  have hint_Bd : Integrable (fun z ↦ 2 * (B z * d)) γ :=
    hpoly _ (2 * (PB * MvPolynomial.C d)) fun z ↦ by simp [hPB z]
  have hint_Cd : Integrable (fun z ↦ 2 * (C z * d)) γ :=
    hpoly _ (2 * (PC * MvPolynomial.C d)) fun z ↦ by simp [hPC z]
  have hEA2 : (∫ z, A z ^ 2 ∂γ) = σ ^ 2 / (n : ℝ) := by
    have : (fun z ↦ A z ^ 2) = fun z ↦ (1 / (n : ℝ)) ^ 2 * (∑ i : Fin n, (1 : ℝ) * z i) ^ 2 := by
      ext z; simp only [A, one_mul]; ring
    rw [this, integral_const_mul, integral_coord_sum_sq_isotropicGaussian σ (fun _ ↦ 1)]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hEB2 : (∫ z, B z ^ 2 ∂γ) = (σ ^ 2 / (n : ℝ)) * ∑ k : Fin dx, b k ^ 2 := by
    have hint_kl : ∀ k l : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (b k * b l) *
            ((∑ i : Fin n, xDesign i k * z i) * (∑ j : Fin n, xDesign j l * z j))) γ := by
      intro k l
      refine hpoly _ (MvPolynomial.C (b k * b l) *
        ((∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) *
         (∑ j : Fin n, MvPolynomial.C (xDesign j l) * MvPolynomial.X j))) fun z ↦ by simp
    have hexp : (fun z ↦ B z ^ 2) = fun z ↦ (1 / (n : ℝ)) ^ 2 * ∑ k : Fin dx, ∑ l : Fin dx,
        (b k * b l) * ((∑ i : Fin n, xDesign i k * z i) * (∑ j : Fin n, xDesign j l * z j)) := by
      ext z
      simp only [B, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
    have hkl_int : ∀ k l : Fin dx,
        (∫ z, (b k * b l) * ((∑ i : Fin n, xDesign i k * z i) *
          (∑ j : Fin n, xDesign j l * z j)) ∂γ) =
        if k = l then (σ ^ 2 * (n : ℝ)) * b k ^ 2 else 0 := by
      intro k l
      rw [integral_const_mul]
      have hint_ij : ∀ i j : Fin n,
          Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
            (xDesign i k * xDesign j l) * (z i * z j)) γ := by
        intro i j
        refine hpoly _ (MvPolynomial.C (xDesign i k * xDesign j l) *
          (MvPolynomial.X i * MvPolynomial.X j)) fun z ↦ by simp
      have hprod : (fun z : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, xDesign i k * z i) * (∑ j : Fin n, xDesign j l * z j)) =
          fun z ↦ ∑ i : Fin n, ∑ j : Fin n, (xDesign i k * xDesign j l) * (z i * z j) := by
        ext z
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hprod, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      have hinner_int : ∀ i : Fin n,
          (∫ z, ∑ j : Fin n, (xDesign i k * xDesign j l) * (z i * z j) ∂γ) =
            σ ^ 2 * (xDesign i k * xDesign i l) := by
        intro i
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        have : ∀ j : Fin n,
            (∫ z, (xDesign i k * xDesign j l) * (z i * z j) ∂γ) =
              if i = j then σ ^ 2 * (xDesign i k * xDesign j l) else 0 := by
          intro j
          rw [integral_const_mul, Quadrature.integral_coord_mul_isotropicGaussianMeasure]
          split_ifs <;> ring
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hinner_int, ← Finset.mul_sum, hxD.2.2 k l]
      split_ifs with hkl
      · subst hkl; ring
      · ring
    have houter : ∀ k : Fin dx,
        (∫ z, ∑ l : Fin dx, (b k * b l) * ((∑ i : Fin n, xDesign i k * z i) *
          (∑ j : Fin n, xDesign j l * z j)) ∂γ) =
        (σ ^ 2 * (n : ℝ)) * b k ^ 2 := by
      intro k
      rw [integral_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
      simp only [hkl_int k, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [houter, ← Finset.mul_sum]
    field_simp
  have hEC2 : (∫ z, C z ^ 2 ∂γ) =
      (σ ^ 4 / (4 * (n : ℝ) ^ 2)) * ((∑ k : Fin dx, c k) ^ 2 + 2 * ∑ k : Fin dx, c k ^ 2) := by
    have hint_kl : ∀ k l : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (c k * c l) * ((∑ i : Fin n, xDesign i k * z i) ^ 2 *
            (∑ r : Fin n, xDesign r l * z r) ^ 2)) γ := by
      intro k l
      refine hpoly _ (MvPolynomial.C (c k * c l) *
        ((∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2 *
         (∑ r : Fin n, MvPolynomial.C (xDesign r l) * MvPolynomial.X r) ^ 2)) fun z ↦ by simp
    have hexp : (fun z ↦ C z ^ 2) = fun z ↦
        (1 / (2 * (n : ℝ) ^ 2)) ^ 2 * ∑ k : Fin dx, ∑ l : Fin dx,
          (c k * c l) * ((∑ i : Fin n, xDesign i k * z i) ^ 2 *
            (∑ r : Fin n, xDesign r l * z r) ^ 2) := by
      ext z
      simp only [C, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
    have houter : ∀ k : Fin dx,
        (∫ z, ∑ l : Fin dx, (c k * c l) * ((∑ i : Fin n, xDesign i k * z i) ^ 2 *
          (∑ r : Fin n, xDesign r l * z r) ^ 2) ∂γ) =
        σ ^ 4 * (n : ℝ) ^ 2 * (∑ l : Fin dx, c k * c l + 2 * c k ^ 2) := by
      intro k
      rw [integral_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
      have hsplit : ∀ l : Fin dx,
          (∫ z, (c k * c l) * ((∑ i : Fin n, xDesign i k * z i) ^ 2 *
            (∑ r : Fin n, xDesign r l * z r) ^ 2) ∂γ) =
          σ ^ 4 * (n : ℝ) ^ 2 * (c k * c l + if k = l then 2 * c k ^ 2 else 0) := by
        intro l
        rw [integral_const_mul, integral_corner_prod_four_isotropicGaussian σ hxD k l]
        split_ifs with hkl
        · subst hkl; ring
        · ring
      simp only [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp_rw [houter, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← sq, ← Finset.mul_sum]
    field_simp
    ring
  have hEAB : (∫ z, A z * B z ∂γ) = 0 := by
    have hint_k : ∀ k : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          b k * ((∑ i : Fin n, (1 : ℝ) * z i) * (∑ j : Fin n, xDesign j k * z j))) γ := by
      intro k
      refine hpoly _ (MvPolynomial.C (b k) *
        ((∑ i : Fin n, MvPolynomial.C (1 : ℝ) * MvPolynomial.X i) *
         (∑ j : Fin n, MvPolynomial.C (xDesign j k) * MvPolynomial.X j))) fun z ↦ by simp
    have hexp : (fun z ↦ A z * B z) = fun z ↦ (1 / (n : ℝ)) ^ 2 * ∑ k : Fin dx,
        b k * ((∑ i : Fin n, (1 : ℝ) * z i) * (∑ j : Fin n, xDesign j k * z j)) := by
      ext z
      dsimp only [A, B]
      rw [mul_mul_mul_comm, ← sq, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp only [one_mul]
      ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have hk0 : ∀ k : Fin dx,
        (∫ z, b k * ((∑ i : Fin n, (1 : ℝ) * z i) * (∑ j : Fin n, xDesign j k * z j)) ∂γ) = 0 := by
      intro k
      rw [integral_const_mul]
      have hint_ij : ∀ i j : Fin n,
          Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ xDesign j k * (z i * z j)) γ := by
        intro i j
        refine hpoly _ (MvPolynomial.C (xDesign j k) *
          (MvPolynomial.X i * MvPolynomial.X j)) fun z ↦ by simp
      have hprod : (fun z : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, (1 : ℝ) * z i) * (∑ j : Fin n, xDesign j k * z j)) =
          fun z ↦ ∑ i : Fin n, ∑ j : Fin n, xDesign j k * (z i * z j) := by
        ext z
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hprod, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      have hinner_int : ∀ i : Fin n,
          (∫ z, ∑ j : Fin n, xDesign j k * (z i * z j) ∂γ) = σ ^ 2 * xDesign i k := by
        intro i
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        have : ∀ j : Fin n,
            (∫ z, xDesign j k * (z i * z j) ∂γ) =
              if i = j then σ ^ 2 * xDesign j k else 0 := by
          intro j
          rw [integral_const_mul, Quadrature.integral_coord_mul_isotropicGaussianMeasure]
          split_ifs <;> ring
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hinner_int, ← Finset.mul_sum, hxD.2.1 k, mul_zero]
    simp_rw [hk0, Finset.sum_const_zero, mul_zero]
  have hEAC : (∫ z, A z * C z ∂γ) = 0 := by
    have hint_k : ∀ k : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          c k * ((∑ i : Fin n, (1 : ℝ) * z i) *
            (∑ j : Fin n, xDesign j k * z j) * (∑ r : Fin n, xDesign r k * z r))) γ := by
      intro k
      refine hpoly _ (MvPolynomial.C (c k) *
        ((∑ i : Fin n, MvPolynomial.C (1 : ℝ) * MvPolynomial.X i) *
         (∑ j : Fin n, MvPolynomial.C (xDesign j k) * MvPolynomial.X j) *
         (∑ r : Fin n, MvPolynomial.C (xDesign r k) * MvPolynomial.X r))) fun z ↦ by simp
    have hexp : (fun z ↦ A z * C z) = fun z ↦ ((1 / (n : ℝ)) * (1 / (2 * (n : ℝ) ^ 2))) *
        ∑ k : Fin dx, c k * ((∑ i : Fin n, (1 : ℝ) * z i) *
          (∑ j : Fin n, xDesign j k * z j) * (∑ r : Fin n, xDesign r k * z r)) := by
      ext z
      dsimp only [A, C]
      rw [mul_mul_mul_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp only [one_mul, sq]
      ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have hk0 : ∀ k : Fin dx,
        (∫ z, c k * ((∑ i : Fin n, (1 : ℝ) * z i) *
          (∑ j : Fin n, xDesign j k * z j) * (∑ r : Fin n, xDesign r k * z r)) ∂γ) = 0 := by
      intro k
      rw [integral_const_mul,
        integral_odd_linear_prod_isotropicGaussian σ (fun _ ↦ 1) (fun j ↦ xDesign j k)
          (fun r ↦ xDesign r k), mul_zero]
    simp_rw [hk0, Finset.sum_const_zero, mul_zero]
  have hEBC : (∫ z, B z * C z ∂γ) = 0 := by
    have hint_kl : ∀ k l : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (b k * c l) * ((∑ i : Fin n, xDesign i k * z i) *
            (∑ j : Fin n, xDesign j l * z j) * (∑ r : Fin n, xDesign r l * z r))) γ := by
      intro k l
      refine hpoly _ (MvPolynomial.C (b k * c l) *
        ((∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) *
         (∑ j : Fin n, MvPolynomial.C (xDesign j l) * MvPolynomial.X j) *
         (∑ r : Fin n, MvPolynomial.C (xDesign r l) * MvPolynomial.X r))) fun z ↦ by simp
    have hexp : (fun z ↦ B z * C z) = fun z ↦ ((1 / (n : ℝ)) * (1 / (2 * (n : ℝ) ^ 2))) *
        ∑ k : Fin dx, ∑ l : Fin dx, (b k * c l) * ((∑ i : Fin n, xDesign i k * z i) *
          (∑ j : Fin n, xDesign j l * z j) * (∑ r : Fin n, xDesign r l * z r)) := by
      ext z
      dsimp only [B, C]
      rw [mul_mul_mul_comm, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [sq]
      ring
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
    have houter : ∀ k : Fin dx,
        (∫ z, ∑ l : Fin dx, (b k * c l) * ((∑ i : Fin n, xDesign i k * z i) *
          (∑ j : Fin n, xDesign j l * z j) * (∑ r : Fin n, xDesign r l * z r)) ∂γ) = 0 := by
      intro k
      rw [integral_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul,
        integral_odd_linear_prod_isotropicGaussian σ (fun i ↦ xDesign i k) (fun j ↦ xDesign j l)
          (fun r ↦ xDesign r l), mul_zero]
    simp_rw [houter, Finset.sum_const_zero, mul_zero]
  have hEA : (∫ z, A z ∂γ) = 0 := by
    change (∫ z : EuclideanSpace ℝ (Fin n), (1 / (n : ℝ)) * ∑ i : Fin n, z i ∂γ) = 0
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i,
      Finset.sum_eq_zero fun i _ ↦ integral_coord_isotropicGaussian σ i, mul_zero]
  have hEB : (∫ z, B z ∂γ) = 0 := by
    change (∫ z : EuclideanSpace ℝ (Fin n), (1 / (n : ℝ)) * ∑ k : Fin dx,
      (∑ i : Fin n, xDesign i k * z i) * b k ∂γ) = 0
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      Integrable.mul_const (integrable_finsetSum Finset.univ fun i _ ↦
        (hint_coord i).const_mul _) _]
    have hk0 : ∀ k : Fin dx,
        (∫ z : EuclideanSpace ℝ (Fin n),
          (∑ i : Fin n, xDesign i k * z i) * b k ∂γ) = 0 := by
      intro k
      rw [integral_mul_const, integral_finsetSum Finset.univ fun i _ ↦ (hint_coord i).const_mul _]
      have hi0 : ∀ i : Fin n,
          (∫ z : EuclideanSpace ℝ (Fin n), xDesign i k * z i ∂γ) = 0 := by
        intro i
        rw [integral_const_mul, integral_coord_isotropicGaussian σ i, mul_zero]
      simp_rw [hi0, Finset.sum_const_zero, zero_mul]
    simp_rw [hk0, Finset.sum_const_zero, mul_zero]
  have hEC : (∫ z, C z ∂γ) = d := by
    have hint_k : ∀ k : Fin dx,
        Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, xDesign i k * z i) ^ 2 * c k) γ := by
      intro k
      refine hpoly _ ((∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2 *
        MvPolynomial.C (c k)) fun z ↦ by simp
    change (∫ z, (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
      (∑ i : Fin n, xDesign i k * z i) ^ 2 * c k ∂γ) = d
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have hterm : ∀ k : Fin dx,
        (∫ z, (∑ i : Fin n, xDesign i k * z i) ^ 2 * c k ∂γ) = (σ ^ 2 * (n : ℝ)) * c k := by
      intro k
      rw [integral_mul_const, integral_coord_sum_sq_isotropicGaussian σ (fun i ↦ xDesign i k)]
      simp only [hxD.sq_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    simp_rw [hterm, ← Finset.mul_sum, d]
    field_simp
  rw [predictionUncertainty_def]
  rw [exact_expectedPrediction_quadModel hn hα β hxD θStar σ x]
  have hsq_decomp :
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (quadModel α β x (quadLsEstimate α β xDesign
          (stackedModel (quadModel α β) xDesign θStar + z)) -
        (quadModel α β x θStar +
          (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1))) ^ 2) =
      fun z ↦ (((((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) -
        2 * (B z * d)) - 2 * (C z * d)) := by
    ext z
    rw [quadModel_quadLsEstimate_add_eq hn hα β hxD θStar x z]
    change (((quadModel α β x θStar + A z) + B z) + C z - (quadModel α β x θStar + d)) ^ 2 = _
    ring
  change (∫ z : EuclideanSpace ℝ (Fin n),
      (quadModel α β x (quadLsEstimate α β xDesign
        (stackedModel (quadModel α β) xDesign θStar + z)) -
      (quadModel α β x θStar +
        (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1))) ^ 2 ∂γ) = _
  have hi1 : Integrable (fun z ↦ A z ^ 2 + B z ^ 2) γ := hint_A2.add hint_B2
  have hi2 : Integrable (fun z ↦ (A z ^ 2 + B z ^ 2) + C z ^ 2) γ := hi1.add hint_C2
  have hi3 : Integrable (fun z ↦ ((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) γ := hi2.add hint_d2
  have hi4 : Integrable (fun z ↦ (((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) γ :=
    hi3.add hint_AB
  have hi5 : Integrable (fun z ↦ ((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
      2 * (A z * C z)) γ := hi4.add hint_AC
  have hi6 : Integrable (fun z ↦ (((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
      2 * (A z * C z)) - 2 * (A z * d)) γ := hi5.sub hint_Ad
  have hi7 : Integrable (fun z ↦ ((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
      2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) γ := hi6.add hint_BC
  have hi8 : Integrable (fun z ↦ (((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
      2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) - 2 * (B z * d)) γ := hi7.sub hint_Bd
  have hs9 : (∫ z, ((((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) - 2 * (B z * d)) -
        2 * (C z * d) ∂γ) =
      (∫ z, (((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) - 2 * (B z * d) ∂γ) -
      ∫ z, 2 * (C z * d) ∂γ := integral_sub hi8 hint_Cd
  have hs8 : (∫ z, (((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z)) - 2 * (B z * d) ∂γ) =
      (∫ z, ((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z) ∂γ) -
      ∫ z, 2 * (B z * d) ∂γ := integral_sub hi7 hint_Bd
  have hs7 : (∫ z, ((((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d)) + 2 * (B z * C z) ∂γ) =
      (∫ z, (((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d) ∂γ) +
      ∫ z, 2 * (B z * C z) ∂γ := integral_add hi6 hint_BC
  have hs6 : (∫ z, (((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z)) - 2 * (A z * d) ∂γ) =
      (∫ z, ((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z) ∂γ) -
      ∫ z, 2 * (A z * d) ∂γ := integral_sub hi5 hint_Ad
  have hs5 : (∫ z, ((((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z)) +
        2 * (A z * C z) ∂γ) =
      (∫ z, (((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z) ∂γ) +
      ∫ z, 2 * (A z * C z) ∂γ := integral_add hi4 hint_AC
  have hs4 : (∫ z, (((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2) + 2 * (A z * B z) ∂γ) =
      (∫ z, ((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2 ∂γ) +
      ∫ z, 2 * (A z * B z) ∂γ := integral_add hi3 hint_AB
  have hs3 : (∫ z, ((A z ^ 2 + B z ^ 2) + C z ^ 2) + d ^ 2 ∂γ) =
      (∫ z, (A z ^ 2 + B z ^ 2) + C z ^ 2 ∂γ) + ∫ z, d ^ 2 ∂γ := integral_add hi2 hint_d2
  have hs2 : (∫ z, (A z ^ 2 + B z ^ 2) + C z ^ 2 ∂γ) =
      (∫ z, A z ^ 2 + B z ^ 2 ∂γ) + ∫ z, C z ^ 2 ∂γ := integral_add hi1 hint_C2
  have hs1 : (∫ z, A z ^ 2 + B z ^ 2 ∂γ) =
      (∫ z, A z ^ 2 ∂γ) + ∫ z, B z ^ 2 ∂γ := integral_add hint_A2 hint_B2
  rw [hsq_decomp, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1,
    integral_const, probReal_univ, one_smul]
  have h2AB : (∫ z, 2 * (A z * B z) ∂γ) = 0 := by rw [integral_const_mul, hEAB, mul_zero]
  have h2AC : (∫ z, 2 * (A z * C z) ∂γ) = 0 := by rw [integral_const_mul, hEAC, mul_zero]
  have h2Ad : (∫ z, 2 * (A z * d) ∂γ) = 0 := by
    rw [integral_const_mul, integral_mul_const, hEA, zero_mul, mul_zero]
  have h2BC : (∫ z, 2 * (B z * C z) ∂γ) = 0 := by rw [integral_const_mul, hEBC, mul_zero]
  have h2Bd : (∫ z, 2 * (B z * d) ∂γ) = 0 := by
    rw [integral_const_mul, integral_mul_const, hEB, zero_mul, mul_zero]
  have h2Cd : (∫ z, 2 * (C z * d) ∂γ) = 2 * d ^ 2 := by
    rw [integral_const_mul, integral_mul_const, hEC]; ring
  rw [hEA2, hEB2, hEC2, h2AB, h2AC, h2Ad, h2BC, h2Bd, h2Cd]
  have hcsq : ∀ k : Fin dx, c k ^ 2 = (β k ^ 2 / α k ^ 4) * (x k ^ 2 - 1) ^ 2 := by
    intro k; simp only [c]; ring
  simp only [d, hcsq, b]
  field_simp
  ring

/-- Bias of the least-squares prediction
(`cor:exact-prediction-uncertainty-toy-example-multivariate`):
whenever $\sigma \ne 0$ and $\sum_{k=1}^{d_x} \frac{\beta_k}{\alpha_k^2}(x_k^2 - 1) \ne 0$,
$\mu_{\tilde{x}}(x) \ne f(x, \theta^*)$. -/
theorem biased_quadModel_prediction_of_ne {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {x : Fin dx → ℝ}
    (hbias : ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) ≠ 0) :
    expectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x ≠
      quadModel α β x θStar := by
  rw [exact_expectedPrediction_quadModel hn hα β hxD θStar σ x, ne_eq, add_eq_left]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hfac : σ ^ 2 / (2 * (n : ℝ)) ≠ 0 := div_ne_zero hσ2 (mul_ne_zero two_ne_zero hn_ne)
  exact mul_ne_zero hfac hbias

end Papers.arxiv_2409_08756

end

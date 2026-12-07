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
# Linearized Least-Squares Estimator and Prediction Uncertainty (Lemma 3 & Proposition 4)

Formalization of Lemma 3 and Proposition 4 from Appendix A of Bubel et al., "Cubature-based
uncertainty estimation for nonlinear regression models" (`arXiv:2409.08756v1`):

1. **Linearized least-squares estimator
   (`lm:least-squares-estimator-linearized-toy-example-multivariate`,
   `\eqref{eq:estimated-linearized-quadratic-model}`)**:
   `quadModelParamGrad`, `quadLinearizedLsEstimate`,
   `isUniqueLeastSquaresEstimate_quadLinearizedModel`, and `quadLinearizedModel_estimate_eq`.
2. **Linearized prediction uncertainty
   (`prop:linearized-prediction-uncertainty-toy-example-multivariate`,
   `\eqref{eq:linearized-prediction-uncertainty}`)**:
   `isUnit_informationMatrix_quadModel_det` and `linearized_predictionUncertainty_quadModel`.

## Main declarations

- `Papers.arxiv_2409_08756.quadModelParamGrad`, `quadLinearizedLsEstimate`,
  `isUniqueLeastSquaresEstimate_quadLinearizedModel`, `quadLinearizedModel_estimate_eq`.
- `isUnit_informationMatrix_quadModel_det`, `linearized_predictionUncertainty_quadModel`.

## Source correspondence

- `appendix.tex`, Lemma 3 and Proposition 4.

## Formalization Notes

- Lemma 3 uses the corrected linear formula in `quadLinearizedLsEstimate` (without the extraneous
  exponent `2` printed in `appendix.tex`, `\eqref{eq:ls-estimator-linearized-quadratic-model}`);
  see `README.md#formalization-notes` and `Papers/arxiv_2409_08756/Errata.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2409_08756

/-! ### 1. Linearized Least-Squares Estimator for the Quadratic Model (Lemma 3) -/

/-- Parameter gradient $\nabla_\theta f(x, \bar{\theta}) \in \mathbb{R}^{d_x + 1}$ of
`quadModel α β` (`\eqref{eq:linearizedmodel}`). -/
def quadModelParamGrad {dx : ℕ} (α β : Fin dx → ℝ) (x : Fin dx → ℝ)
    (θBar : Fin (dx + 1) → ℝ) : Fin (dx + 1) → ℝ :=
  Fin.cases 1 (fun k ↦ α k * x k + β k * θBar k.succ * x k ^ 2)

/-- Coordinate `0` of `quadModelParamGrad`. -/
@[simp]
theorem quadModelParamGrad_zero {dx : ℕ} (α β : Fin dx → ℝ) (x : Fin dx → ℝ)
    (θBar : Fin (dx + 1) → ℝ) :
    quadModelParamGrad α β x θBar 0 = 1 :=
  rfl

/-- Coordinate `k.succ` of `quadModelParamGrad`. -/
@[simp]
theorem quadModelParamGrad_succ {dx : ℕ} (α β : Fin dx → ℝ) (x : Fin dx → ℝ)
    (θBar : Fin (dx + 1) → ℝ) (k : Fin dx) :
    quadModelParamGrad α β x θBar k.succ = α k * x k + β k * θBar k.succ * x k ^ 2 :=
  rfl

/-- Closed-form least-squares estimator
$\hat{\theta}_{f_{\bar{\theta}}^{\mathrm{LIN}}}(\tilde{x}, \tilde{y})$ for the linearized
quadratic model on an orthogonal corner design
(`lm:least-squares-estimator-linearized-toy-example-multivariate`, with the linear formula in
`∑ i, xDesign i k * zRes i`). -/
def quadLinearizedLsEstimate {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (θBar : Fin (dx + 1) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : Fin (dx + 1) → ℝ :=
  let zRes : Fin n → ℝ := fun i ↦
    y i - (quadModel α β (xDesign i) θBar -
      ∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j)
  Fin.cases
    ((1 / (n : ℝ)) * ∑ i : Fin n, zRes i -
      ∑ k : Fin dx, (β k / (α k * (n : ℝ))) * θBar k.succ *
        (∑ i : Fin n, xDesign i k * zRes i))
    (fun k ↦ (1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i)

private lemma sum_sq_orthogonal_design {n dx : ℕ}
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (c0 : ℝ) (c : Fin dx → ℝ) :
    ∑ i : Fin n, (c0 + ∑ k : Fin dx, c k * xDesign i k) ^ 2 =
      (n : ℝ) * c0 ^ 2 + (n : ℝ) * ∑ k : Fin dx, c k ^ 2 := by
  have hsq : ∀ i : Fin n,
      (c0 + ∑ k : Fin dx, c k * xDesign i k) ^ 2 =
        c0 ^ 2 + 2 * c0 * ∑ k : Fin dx, c k * xDesign i k +
          ∑ k : Fin dx, ∑ l : Fin dx, c k * c l * (xDesign i k * xDesign i l) := by
    intro i
    have hsq_sum : (∑ k : Fin dx, c k * xDesign i k) ^ 2 =
        ∑ k : Fin dx, ∑ l : Fin dx, c k * c l * (xDesign i k * xDesign i l) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [add_sq, hsq_sum]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hlin0 : ∑ i : Fin n, ∑ k : Fin dx, c k * xDesign i k = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, hxD.2.1 k, mul_zero]
  rw [hlin0, mul_zero, add_zero, add_right_inj, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin dx,
      ∑ i : Fin n, c k * c l * (xDesign i k * xDesign i l) =
        if k = l then (n : ℝ) * c k ^ 2 else 0 := by
    intro l
    rw [← Finset.mul_sum, hxD.2.2 k l]
    split_ifs with hkl
    · subst hkl; ring
    · ring
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Lemma 3 (Part I)**: On an orthogonal corner design with `0 < n` and `α k ≠ 0`,
`quadLinearizedLsEstimate α β xDesign θBar y` is the unique global least-squares estimator for
`linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar`
(`lm:least-squares-estimator-linearized-toy-example-multivariate`). -/
theorem isUniqueLeastSquaresEstimate_quadLinearizedModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsUniqueLeastSquaresEstimate
      (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
      xDesign y (quadLinearizedLsEstimate α β xDesign θBar y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set zRes : Fin n → ℝ := fun i ↦
    y i - (quadModel α β (xDesign i) θBar -
      ∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j)
  have hlin_eval : ∀ (i : Fin n) (θ : Fin (dx + 1) → ℝ),
      linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar (xDesign i) θ - y i =
        (θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ) +
          ∑ k : Fin dx, (α k * θ k.succ) * xDesign i k - zRes i := by
    intro i θ
    simp only [linearizedModel_def, quadModel_apply, Fin.sum_univ_succ, quadModelParamGrad_zero,
      quadModelParamGrad_succ, hxD.sq_eq_one i, mul_one, zRes, mul_sub, add_mul]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcomm : (∑ x : Fin dx, α x * xDesign i x * θ x.succ) =
        ∑ x : Fin dx, α x * θ x.succ * xDesign i x :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcomm]
    ring
  have hdecomp : ∀ θ : Fin (dx + 1) → ℝ,
      let u0 : ℝ := θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
        (1 / (n : ℝ)) * ∑ i : Fin n, zRes i
      let u : Fin dx → ℝ := fun k ↦
        α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i
      let r : Fin n → ℝ := fun i ↦
        (1 / (n : ℝ)) * ∑ j : Fin n, zRes j +
          ∑ k : Fin dx, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * zRes j) * xDesign i k - zRes i
      sseLoss (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar) xDesign y θ =
        (n : ℝ) * u0 ^ 2 + (n : ℝ) * ∑ k : Fin dx, u k ^ 2 + ∑ i : Fin n, r i ^ 2 := by
    intro θ u0 u r
    have hpoint : ∀ i : Fin n,
        linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar (xDesign i) θ - y i =
          (u0 + ∑ k : Fin dx, u k * xDesign i k) + r i := by
      intro i
      rw [hlin_eval i θ]
      simp only [u0, u, r, sub_mul, Finset.sum_sub_distrib]
      ring
    have hr_sum : ∑ i : Fin n, r i = 0 := by
      simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_comm]
      have hzero : ∀ k : Fin dx,
          ∑ i : Fin n, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * zRes j) * xDesign i k = 0 := by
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
          xDesign i k * ∑ l : Fin dx, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * zRes j) *
            xDesign i l =
          ∑ l : Fin dx, xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * zRes j) *
            xDesign i l) := fun i ↦ Finset.mul_sum _ _ _
      simp_rw [hdist]
      rw [Finset.sum_comm]
      have horth : ∀ l : Fin dx,
          ∑ i : Fin n, xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * zRes j) *
            xDesign i l) =
            if k = l then ∑ j : Fin n, xDesign j k * zRes j else 0 := by
        intro l
        have hterm : ∀ i : Fin n,
            xDesign i k * (((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * zRes j) * xDesign i l) =
              ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j l * zRes j) * (xDesign i k * xDesign i l) :=
          fun i ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum, hxD.2.2 k l]
        split_ifs with hkl
        · subst hkl; field_simp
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
          (n : ℝ) * u0 ^ 2 + (n : ℝ) * ∑ k : Fin dx, u k ^ 2 :=
      sum_sq_orthogonal_design hxD u0 u
    rw [sseLoss_def]
    have hrewrite : ∀ i : Fin n,
        (y i - linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar (xDesign i) θ) ^ 2 =
          (u0 + ∑ k : Fin dx, u k * xDesign i k) ^ 2 +
            2 * (u0 + ∑ k : Fin dx, u k * xDesign i k) * r i + r i ^ 2 := by
      intro i
      have hneg :
          y i - linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar (xDesign i) θ =
            -(linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar (xDesign i) θ -
              y i) := by
        ring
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
  set θhat := quadLinearizedLsEstimate α β xDesign θBar y
  have hu_hat : ∀ k : Fin dx,
      α k * θhat k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i = 0 := by
    intro k
    have hαk := hα k
    change α k * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) -
      (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i = 0
    field_simp
    ring
  have hu0_hat :
      θhat 0 + ∑ k : Fin dx, β k * θBar k.succ * θhat k.succ -
        (1 / (n : ℝ)) * ∑ i : Fin n, zRes i = 0 := by
    change ((1 / (n : ℝ)) * ∑ i : Fin n, zRes i -
        ∑ k : Fin dx, (β k / (α k * (n : ℝ))) * θBar k.succ *
          (∑ i : Fin n, xDesign i k * zRes i)) +
      ∑ k : Fin dx, β k * θBar k.succ *
        ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) -
      (1 / (n : ℝ)) * ∑ i : Fin n, zRes i = 0
    have hterm : ∀ k : Fin dx,
        β k * θBar k.succ * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) =
          (β k / (α k * (n : ℝ))) * θBar k.succ * ∑ i : Fin n, xDesign i k * zRes i := by
      intro k
      have hαk := hα k
      field_simp
    simp_rw [hterm]
    ring
  have hsse_hat :
      sseLoss (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar) xDesign y θhat =
        ∑ i : Fin n, ((1 / (n : ℝ)) * ∑ j : Fin n, zRes j +
          ∑ k : Fin dx, ((1 / (n : ℝ)) * ∑ j : Fin n, xDesign j k * zRes j) * xDesign i k -
          zRes i) ^ 2 := by
    rw [hdecomp θhat]
    simp only [hu0_hat, hu_hat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  refine ⟨?_, fun θ hle ↦ ?_⟩
  · intro θ
    rw [hdecomp θ, hsse_hat]
    have hnonneg :
        0 ≤ (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
          (1 / (n : ℝ)) * ∑ i : Fin n, zRes i) ^ 2 +
          (n : ℝ) * ∑ k : Fin dx,
            (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i) ^ 2 := by
      positivity
    linarith
  · have hle' :
        sseLoss (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar) xDesign y θ ≤
          sseLoss (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar) xDesign y θhat :=
      hle θhat
    rw [hdecomp θ, hsse_hat] at hle'
    have h1 :
        (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
          (1 / (n : ℝ)) * ∑ i : Fin n, zRes i) ^ 2 ≤ 0 := by
      have : 0 ≤ (n : ℝ) * ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i) ^ 2 := by positivity
      linarith
    have h2 :
        (n : ℝ) * ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i) ^ 2 ≤ 0 := by
      have : 0 ≤ (n : ℝ) * (θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
          (1 / (n : ℝ)) * ∑ i : Fin n, zRes i) ^ 2 := by positivity
      linarith
    have hu0 :
        θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
          (1 / (n : ℝ)) * ∑ i : Fin n, zRes i = 0 := by
      have hsq : (θ 0 + ∑ k : Fin dx, β k * θBar k.succ * θ k.succ -
          (1 / (n : ℝ)) * ∑ i : Fin n, zRes i) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h1 hn_pos
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hu : ∀ k : Fin dx,
        α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i = 0 := by
      have hsum : ∑ k : Fin dx,
          (α k * θ k.succ - (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h2 hn_pos
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
        (le_antisymm hsum (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
      intro k
      exact sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
    have hsucc_eq : ∀ k : Fin dx, θ k.succ = θhat k.succ := by
      intro k
      have hαk := hα k
      have hk := hu k
      change θ k.succ = (1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i
      apply mul_left_cancel₀ hαk
      linarith [show α k * ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) =
        (1 / (n : ℝ)) * ∑ i : Fin n, xDesign i k * zRes i by field_simp]
    ext j
    refine Fin.cases ?_ (fun k ↦ hsucc_eq k) j
    simp_rw [hsucc_eq] at hu0
    linarith

/-- **Lemma 3 (Part II)**: Explicit formula for the estimated linearized quadratic model
$f_{\bar{\theta}}^{\mathrm{LIN}}(x,
\hat{\theta}_{f_{\bar{\theta}}^{\mathrm{LIN}}}(\tilde{x}, \tilde{y}))$
(`\eqref{eq:estimated-linearized-quadratic-model}`). -/
theorem quadLinearizedModel_estimate_eq {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θBar : Fin (dx + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : Fin dx → ℝ) :
    let cBar : (Fin dx → ℝ) → ℝ := fun u ↦
      quadModel α β u θBar -
        ∑ j : Fin (dx + 1), quadModelParamGrad α β u θBar j * θBar j
    let zRes : Fin n → ℝ := fun i ↦ y i - cBar (xDesign i)
    linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
      (quadLinearizedLsEstimate α β xDesign θBar y) =
      cBar x + (1 / (n : ℝ)) * ∑ i : Fin n, zRes i +
        ∑ k : Fin dx, (1 / (n : ℝ)) *
          (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) *
          (∑ i : Fin n, xDesign i k * zRes i) := by
  intro cBar zRes
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcBar_x : cBar x = quadModel α β x θBar -
      (θBar 0 + ∑ k : Fin dx, (α k * x k + β k * θBar k.succ * x k ^ 2) * θBar k.succ) := by
    simp [cBar, Fin.sum_univ_succ]
  have hest0 : quadLinearizedLsEstimate α β xDesign θBar y 0 =
      (1 / (n : ℝ)) * ∑ i : Fin n, zRes i -
        ∑ k : Fin dx, (β k / (α k * (n : ℝ))) * θBar k.succ *
          (∑ i : Fin n, xDesign i k * zRes i) := rfl
  have hest_succ : ∀ k : Fin dx, quadLinearizedLsEstimate α β xDesign θBar y k.succ =
      (1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i := fun _ ↦ rfl
  simp only [linearizedModel_def, Fin.sum_univ_succ, quadModelParamGrad_zero,
    quadModelParamGrad_succ, one_mul, hest0, hest_succ]
  have hterm : ∀ k : Fin dx,
      (α k * x k + β k * θBar k.succ * x k ^ 2) *
        ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) -
      (β k / (α k * (n : ℝ))) * θBar k.succ * (∑ i : Fin n, xDesign i k * zRes i) =
      (1 / (n : ℝ)) * (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) *
        (∑ i : Fin n, xDesign i k * zRes i) := by
    intro k
    have hαk := hα k
    field_simp
    ring
  have hsplit :
      ∑ k : Fin dx, (α k * x k + β k * θBar k.succ * x k ^ 2) *
        ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i - θBar k.succ) =
      ∑ k : Fin dx, ((α k * x k + β k * θBar k.succ * x k ^ 2) *
          ((1 / (α k * (n : ℝ))) * ∑ i : Fin n, xDesign i k * zRes i) -
        (β k / (α k * (n : ℝ))) * θBar k.succ * (∑ i : Fin n, xDesign i k * zRes i)) -
      ∑ k : Fin dx, (α k * x k + β k * θBar k.succ * x k ^ 2) * θBar k.succ +
      ∑ k : Fin dx, (β k / (α k * (n : ℝ))) * θBar k.succ *
        (∑ i : Fin n, xDesign i k * zRes i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcBar_x, hsplit]
  simp_rw [hterm]
  ring

/-! ### 2. Nonsingularity of Information Matrix & Linearized Uncertainty (Proposition 4) -/

/-- Nonsingularity of the linearized information matrix $M_{\mathrm{info}}$ for `quadModel` on
an orthogonal corner design (`0 < n`, `α k ≠ 0`, `σ ≠ 0`), established directly by showing
$M_{\mathrm{info}} \cdot v = 0 \implies v = 0$. -/
theorem isUnit_informationMatrix_quadModel_det {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (informationMatrix (quadModelParamGrad α β) xDesign θBar σ).det := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  by_contra hdet
  rw [isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨v, hv_ne, hv0⟩
  have hquad : v ⬝ᵥ (informationMatrix (quadModelParamGrad α β) xDesign θBar σ *ᵥ v) = 0 := by
    rw [hv0, dotProduct_zero]
  have hsum_sq :
      v ⬝ᵥ (informationMatrix (quadModelParamGrad α β) xDesign θBar σ *ᵥ v) =
        (σ ^ 2)⁻¹ * ∑ i : Fin n,
          ((v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) +
            ∑ k : Fin dx, (α k * v k.succ) * xDesign i k) ^ 2 := by
    rw [informationMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    congr 1
    simp only [dotProduct, Matrix.mulVec, stackedJacobian_def, Fin.sum_univ_succ,
      quadModelParamGrad_zero, quadModelParamGrad_succ, hxD.sq_eq_one, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_mul, Finset.sum_add_distrib]
    have hcomm : (∑ x : Fin dx, α x * xDesign i x * v x.succ) =
        ∑ x : Fin dx, α x * v x.succ * xDesign i x :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcomm]
    ring
  rw [hsum_sq, mul_eq_zero] at hquad
  have hsq0 : ∑ i : Fin n,
      ((v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) +
        ∑ k : Fin dx, (α k * v k.succ) * xDesign i k) ^ 2 = 0 :=
    hquad.resolve_left (inv_ne_zero hσ2)
  have horth :
      ∑ i : Fin n,
        ((v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) +
          ∑ k : Fin dx, (α k * v k.succ) * xDesign i k) ^ 2 =
        (n : ℝ) * (v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) ^ 2 +
          (n : ℝ) * ∑ k : Fin dx, (α k * v k.succ) ^ 2 :=
    sum_sq_orthogonal_design hxD _ _
  rw [horth] at hsq0
  have h1 : (n : ℝ) * (v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) ^ 2 = 0 := by
    have ha : 0 ≤ (n : ℝ) * (v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) ^ 2 := by positivity
    have hb : 0 ≤ (n : ℝ) * ∑ k : Fin dx, (α k * v k.succ) ^ 2 := by positivity
    linarith
  have h2 : (n : ℝ) * ∑ k : Fin dx, (α k * v k.succ) ^ 2 = 0 := by
    have ha : 0 ≤ (n : ℝ) * (v 0 + ∑ k : Fin dx, β k * θBar k.succ * v k.succ) ^ 2 := by positivity
    have hb : 0 ≤ (n : ℝ) * ∑ k : Fin dx, (α k * v k.succ) ^ 2 := by positivity
    linarith
  have hv_succ : ∀ k : Fin dx, v k.succ = 0 := by
    have hsum0 : ∑ k : Fin dx, (α k * v k.succ) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left hn_ne
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0
    intro k
    have hsq := hall k (Finset.mem_univ k)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left (hα k)
  have hv_zero : v 0 = 0 := by
    have hsq := (mul_eq_zero.mp h1).resolve_left hn_ne
    have hlin := sq_eq_zero_iff.mp hsq
    simp_rw [hv_succ, mul_zero, Finset.sum_const_zero, add_zero] at hlin
    exact hlin
  apply hv_ne
  ext j
  exact Fin.cases hv_zero hv_succ j

private lemma integral_coord_isotropicGaussian_lin {n : ℕ} (σ : ℝ) (i : Fin n) :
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

private lemma integral_coord_sum_sq_isotropicGaussian_lin {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) :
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

/-- **Proposition 4**: Closed-form linearization approximation
$V_{\tilde{x}, \tilde{y}}^{\mathrm{LIN}}(x) =
\frac{\sigma^2}{n}\left(1 + \sum_{k=1}^{d_x}\left(x_k +
\frac{\beta_k}{\alpha_k}(x_k^2 - 1)\bar{\theta}_k\right)^2\right)$
to the prediction uncertainty of `quadModel α β`
(`\eqref{eq:linearized-prediction-uncertainty}`). -/
theorem linearized_predictionUncertainty_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : Fin dx → ℝ) :
    linearizedPredictionUncertainty (quadModelParamGrad α β) xDesign θBar σ x =
      (σ ^ 2 / (n : ℝ)) *
        (1 + ∑ k : Fin dx, (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdet := isUnit_informationMatrix_quadModel_det hn hα β hxD θBar hσ
  rw [← variance_linearizedModel_eq_linearizedPredictionUncertainty
    (quadModel α β) (quadModelParamGrad α β) xDesign θBar θBar hσ hdet x]
  have hest : ∀ y : EuclideanSpace ℝ (Fin n),
      linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ y =
        quadLinearizedLsEstimate α β xDesign θBar y := by
    intro y
    have h1 := isUniqueLeastSquaresEstimate_linearizedModel
      (quadModel α β) (quadModelParamGrad α β) xDesign θBar hσ hdet y
    have h2 := isUniqueLeastSquaresEstimate_quadLinearizedModel hn hα β hxD θBar y
    exact (h1.2 _ h2.1).symm
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  let f0 := linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x θBar
  let b : Fin dx → ℝ := fun k ↦ x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ
  let A : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, z i
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (1 / (n : ℝ)) * ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) * b k
  have hpert : ∀ z : EuclideanSpace ℝ (Fin n),
      linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
        (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
          (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
            xDesign θBar + z)) =
        f0 + A z + B z := by
    intro z
    rw [hest, quadLinearizedModel_estimate_eq hn hα β xDesign θBar _ x]
    have hzRes : ∀ i : Fin n,
        (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
          xDesign θBar + z) i -
        (quadModel α β (xDesign i) θBar -
          ∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j) =
        ∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j + z i := by
      intro i
      simp [linearizedModel_def]
      ring
    simp_rw [hzRes]
    have hsum1 : ∑ i : Fin n,
        (∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j + z i) =
        (n : ℝ) * (θBar 0 + ∑ k : Fin dx, β k * θBar k.succ * θBar k.succ) + ∑ i : Fin n, z i := by
      simp only [Fin.sum_univ_succ, quadModelParamGrad_zero, quadModelParamGrad_succ,
        hxD.sq_eq_one, mul_one, add_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_comm]
      have h0 : ∀ k : Fin dx,
          ∑ i : Fin n, α k * xDesign i k * θBar k.succ = 0 := by
        intro k
        have : ∀ i : Fin n, α k * xDesign i k * θBar k.succ = (α k * θBar k.succ) * xDesign i k :=
          fun _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, hxD.2.1 k, mul_zero]
      simp only [h0, Finset.sum_const_zero, zero_add, one_mul, add_left_inj]
      rw [mul_add]
    have hsum2 : ∀ k : Fin dx,
        ∑ i : Fin n, xDesign i k *
          (∑ j : Fin (dx + 1), quadModelParamGrad α β (xDesign i) θBar j * θBar j + z i) =
        (n : ℝ) * (α k * θBar k.succ) + ∑ i : Fin n, xDesign i k * z i := by
      intro k
      simp only [Fin.sum_univ_succ, quadModelParamGrad_zero, quadModelParamGrad_succ,
        hxD.sq_eq_one, mul_one, add_mul]
      have hsplit2 : ∀ i : Fin n,
          xDesign i k *
            (1 * θBar 0 +
              (∑ l : Fin dx,
                (α l * xDesign i l * θBar l.succ + β l * θBar l.succ * θBar l.succ)) +
              z i) =
          xDesign i k * θBar 0 +
            (∑ l : Fin dx, xDesign i k *
              (α l * xDesign i l * θBar l.succ + β l * θBar l.succ * θBar l.succ)) +
            xDesign i k * z i := by
        intro i
        rw [mul_add, mul_add, one_mul, Finset.mul_sum]
      simp_rw [hsplit2, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hxD.2.1 k, zero_mul, zero_add, Finset.sum_comm]
      have horth : ∀ l : Fin dx,
          ∑ i : Fin n, xDesign i k *
            (α l * xDesign i l * θBar l.succ + β l * θBar l.succ * θBar l.succ) =
            if k = l then (n : ℝ) * (α k * θBar k.succ) else 0 := by
        intro l
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hxD.2.1 k, zero_mul, add_zero]
        have : ∀ i : Fin n, xDesign i k * (α l * xDesign i l * θBar l.succ) =
            (α l * θBar l.succ) * (xDesign i k * xDesign i l) := fun _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, hxD.2.2 k l]
        split_ifs with hkl
        · subst hkl; ring
        · ring
      simp only [horth]
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hsum1, hsum2]
    have hterm : ∀ k : Fin dx,
        (1 / (n : ℝ)) * (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) *
          ((n : ℝ) * (α k * θBar k.succ) + ∑ i : Fin n, xDesign i k * z i) =
        ((α k * x k + β k * θBar k.succ * x k ^ 2) * θBar k.succ -
          β k * θBar k.succ * θBar k.succ) +
        (1 / (n : ℝ)) * ((∑ i : Fin n, xDesign i k * z i) * b k) := by
      intro k
      have hαk := hα k
      dsimp only [b]
      field_simp
      ring
    simp only [f0, linearizedModel_def, Fin.sum_univ_succ, quadModelParamGrad_zero,
      quadModelParamGrad_succ, one_mul, A, B, sub_self, mul_zero, Finset.sum_const_zero]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0 : (1 / (n : ℝ)) * ((n : ℝ) * (θBar 0 + ∑ k : Fin dx, β k * θBar k.succ * θBar k.succ)) =
        θBar 0 + ∑ k : Fin dx, β k * θBar k.succ * θBar k.succ := by
      rw [← mul_assoc, one_div_mul_cancel hn_ne, one_mul]
    rw [mul_add, h0]
    ring
  have hint_coord : ∀ i : Fin n, Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) γ := by
    intro i
    let Q : MvPolynomial (Fin n) ℝ := MvPolynomial.X i
    have hQ : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
        fun z ↦ MvPolynomial.eval (fun m ↦ z m) Q := by ext z; simp [Q]
    rw [hQ]
    exact Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ Q
  have hint_A : Integrable A γ :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i) _
  have hint_B : Integrable B γ :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun k _ ↦
      Integrable.mul_const (integrable_finsetSum Finset.univ fun i _ ↦
        (hint_coord i).const_mul _) _) _
  have hEA : (∫ z, A z ∂γ) = 0 := by
    change (∫ z : EuclideanSpace ℝ (Fin n), (1 / (n : ℝ)) * ∑ i : Fin n, z i ∂γ) = 0
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i,
      Finset.sum_eq_zero fun i _ ↦ integral_coord_isotropicGaussian_lin σ i, mul_zero]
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
        rw [integral_const_mul, integral_coord_isotropicGaussian_lin σ i, mul_zero]
      simp_rw [hi0, Finset.sum_const_zero, zero_mul]
    simp_rw [hk0, Finset.sum_const_zero, mul_zero]
  rw [predictionUncertainty_def]
  have hmean : (∫ z : EuclideanSpace ℝ (Fin n),
      linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
        (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
          (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
            xDesign θBar + z)) ∂γ) = f0 := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
        linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
          (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
            (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
              xDesign θBar + z))) = fun z ↦ (f0 + A z) + B z := by
      ext z; exact hpert z
    have hint_f0A : Integrable (fun z ↦ f0 + A z) γ := (integrable_const f0).add hint_A
    have h1 : (∫ z, (f0 + A z) + B z ∂γ) = (∫ z, f0 + A z ∂γ) + ∫ z, B z ∂γ :=
      integral_add hint_f0A hint_B
    have h2 : (∫ z, f0 + A z ∂γ) = (∫ z, f0 ∂γ) + ∫ z, A z ∂γ :=
      integral_add (integrable_const f0) hint_A
    rw [hfun, h1, h2, integral_const, probReal_univ, one_smul, hEA, hEB, add_zero, add_zero]
  change (∫ z : EuclideanSpace ℝ (Fin n),
      (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
        (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
          (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
            xDesign θBar + z)) -
      (∫ z' : EuclideanSpace ℝ (Fin n),
        linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
          (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
            (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
              xDesign θBar + z')) ∂γ)) ^ 2 ∂γ) = _
  rw [hmean]
  have hvar_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar x
        (linearizedLsEstimate (quadModel α β) (quadModelParamGrad α β) xDesign θBar σ
          (stackedModel (linearizedModel (quadModel α β) (quadModelParamGrad α β) θBar)
            xDesign θBar + z)) - f0) ^ 2) =
      fun z ↦ (A z + B z) ^ 2 := by
    ext z; rw [hpert z]; ring
  rw [hvar_eq]
  have hAB_lin : ∀ z : EuclideanSpace ℝ (Fin n),
      A z + B z = (1 / (n : ℝ)) * ∑ i : Fin n, (1 + ∑ k : Fin dx, b k * xDesign i k) * z i := by
    intro z
    simp only [A, B, add_mul, one_mul, Finset.sum_add_distrib, ← mul_add]
    congr 1
    rw [add_right_inj]
    have hswap : ∑ k : Fin dx, (∑ i : Fin n, xDesign i k * z i) * b k =
        ∑ i : Fin n, (∑ k : Fin dx, b k * xDesign i k) * z i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact hswap
  have hsq_lin : (fun z ↦ (A z + B z) ^ 2) = fun z ↦
      (1 / (n : ℝ)) ^ 2 * (∑ i : Fin n, (1 + ∑ k : Fin dx, b k * xDesign i k) * z i) ^ 2 := by
    ext z; rw [hAB_lin z]; ring
  rw [hsq_lin, integral_const_mul,
    integral_coord_sum_sq_isotropicGaussian_lin σ (fun i ↦ 1 + ∑ k : Fin dx, b k * xDesign i k)]
  have hnorm_w : ∑ i : Fin n, (1 + ∑ k : Fin dx, b k * xDesign i k) ^ 2 =
      (n : ℝ) * (1 + ∑ k : Fin dx, b k ^ 2) := by
    rw [sum_sq_orthogonal_design hxD 1 b]
    ring
  rw [hnorm_w]
  simp only [b]
  field_simp

end Papers.arxiv_2409_08756

end

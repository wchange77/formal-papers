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

public import Papers.arxiv_2409_08756.LinearizedQuadratic
public import Papers.arxiv_2409_08756.QuadraticExactness

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sigma-Point Closed Form and Cubature Exactness Comparison (Proposition 5 & Corollary 6)

Formalization of Proposition 5 and Corollary 6 from Section 3.1 and Appendix A of Bubel et al.,
"Cubature-based uncertainty estimation for nonlinear regression models" (`arXiv:2409.08756v1`):

1. **Sigma-point closed-form expressions
   (`prop:sigma-point-prediction-uncertainty-toy-example-multivariate`,
   `\eqref{eq:sigma-point-prediction-uncertainty-quadratic-model}`)**:
   `sigmaPoint_perturbedPrediction_quadModel`, `sigmaPoint_expectedPrediction_quadModel`, and
   `sigmaPoint_predictionUncertainty_quadModel`.
2. **Fifth-degree cubature exactness
   (`cor:comparison-of-prediction-uncertainty-measures-toy-example-multivariate`,
   `\eqref{eq:mcnamee-stenger-and-lu-darmofal-are-exact}`)**:
   `quadPerturbedPoly`, `quadModel_ms_eq_exact`, and `quadModel_ld_eq_exact`.
3. **Strict inexactness ordering
   (`\eqref{eq:sigma-point-uncertainty-between-linearized-and-exact-uncertainty-multivariate}`)**:
   `quadModel_lin_lt_exact_lt_sp` showing
   $V_{\tilde{x}, \tilde{y}}^{\mathrm{LIN}}(x) < V_{\tilde{x}}(x) <
   V_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x)$
   for $\kappa > 2n$, same-sign nonzero quadratic coefficients $\beta_k$, and non-corner inputs
   $x \in [-1, 1]^{d_x} \setminus \{-1, 1\}^{d_x}$, together with corner equality
   `quadModel_lin_eq_exact_eq_sp_on_corners`.
4. **Section 3.1 Validation Benchmark Specialization**:
   `validationBenchmark_luDarmofal_exact` specializing the exactness and underestimation results
   to `validationFactorialDesign`, `validationThetaStar`, and `validationSigma`.

## Main declarations

- `Papers.arxiv_2409_08756.sigmaPoint_expectedPrediction_quadModel`,
  `sigmaPoint_predictionUncertainty_quadModel`.
- `quadPerturbedPoly`, `quadModel_ms_eq_exact`, `quadModel_ld_eq_exact`.
- `quadModel_lin_lt_exact_lt_sp`, `quadModel_lin_eq_exact_eq_sp_on_corners`.
- `validationBenchmark_luDarmofal_exact`.

## Source correspondence

- `text.tex`, Section 3.1
  (`\eqref{eq:validationloss}`–`\eqref{eq:factorial-design-for-validation}`).
- `appendix.tex`, Proposition 5 and Corollary 6.
- Note: in `appendix.tex`, `\eqref{eq:sigma-point-prediction-uncertainty,step2.2}` prints
  $\alpha_k$ in the denominator instead of $\alpha_k^2$ (whereas
  `\eqref{eq:exact-expected-prediction-quadratic-model}`
  and `\eqref{eq:sigma-point-prediction-uncertainty-quadratic-model}` have $\alpha_k^2$);
  `sigmaPoint_expectedPrediction_quadModel` states the exact identity with $\alpha_k^2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2409_08756

/-! ### 1. Sigma-Point Closed-Form Prediction Uncertainty (Proposition 5) -/

/-- Evaluation of the perturbed quadratic model at axial sigma points $\pm \delta e_i$
(`\eqref{eq:sigma-point-prediction-uncertainty,step2.1}`). -/
theorem sigmaPoint_perturbedPrediction_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) (i : Fin n) (s : ℝ) :
    perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
      (stackedModel (quadModel α β) xDesign θBar) x (s • EuclideanSpace.single i 1) =
      quadModel α β x θBar +
        (s / (n : ℝ)) * (1 + ∑ k : Fin dx,
          (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) * xDesign i k) +
        (s ^ 2 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [perturbedPrediction_def,
    quadModel_quadLsEstimate_add_eq hn hα β hxD θBar x (s • EuclideanSpace.single i 1)]
  have hsum_single : ∑ j : Fin n, (s • EuclideanSpace.single i (1 : ℝ)) j = s := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [PiLp.smul_apply, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_xsingle : ∀ k : Fin dx,
      ∑ j : Fin n, xDesign j k * (s • EuclideanSpace.single i (1 : ℝ)) j = s * xDesign i k := by
    intro k
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj; simp [PiLp.smul_apply, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hsum_single, hsum_xsingle]
  have hsq_term : ∀ k : Fin dx,
      (s * xDesign i k) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) =
        s ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) := by
    intro k
    have hx2 := hxD.sq_eq_one i k
    calc
      (s * xDesign i k) ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1))
          = s ^ 2 * xDesign i k ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) := by ring
      _ = s ^ 2 * ((β k / α k ^ 2) * (x k ^ 2 - 1)) := by rw [hx2, mul_one]
  simp_rw [hsq_term, ← Finset.mul_sum]
  field_simp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (xDesign i _)]
  ring

/-- **Proposition 5 (Part I)**: Sigma-point expected prediction
$\mu_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x) =
f(x, \bar{\theta}) + \frac{\sigma^2}{2n}\sum_{k=1}^{d_x} \frac{\beta_k}{\alpha_k^2}(x_k^2 - 1)$
(`\eqref{eq:sigma-point-prediction-uncertainty,step2.2}`). -/
theorem sigmaPoint_expectedPrediction_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) (σ : ℝ) {κ : ℝ} (hκ : -(n : ℝ) < κ) (x : Fin dx → ℝ) :
    spExpectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) σ κ x =
      quadModel α β x θBar +
        (σ ^ 2 / (2 * (n : ℝ))) * ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnκ : (n : ℝ) + κ ≠ 0 := by linarith
  rw [spExpectedPrediction_def, cubatureExpectedPrediction_def,
    Quadrature.CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Quadrature.sigmaPointRule_weights_none, Quadrature.sigmaPointRule_nodes_none,
    Quadrature.sigmaPointRule_weights_some, Quadrature.sigmaPointRule_nodes_some,
    ite_true, Bool.false_eq_true, ite_false]
  have h0 : perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
      (stackedModel (quadModel α β) xDesign θBar) x 0 = quadModel α β x θBar := by
    rw [perturbedPrediction_def, add_zero, quadLsEstimate_stackedModel hn hα β hxD θBar]
  have hpos : ∀ i : Fin n,
      perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) x
        (Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1) =
      quadModel α β x θBar +
        (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx,
          (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) * xDesign i k) +
        (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) *
          ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) :=
    fun i ↦ sigmaPoint_perturbedPrediction_quadModel hn hα β hxD θBar x i _
  have hneg : ∀ i : Fin n,
      perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) x
        (-(Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1)) =
      quadModel α β x θBar +
        (-Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx,
          (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) * xDesign i k) +
        ((-Quadrature.sigmaPointDelta n σ κ) ^ 2 / (2 * (n : ℝ) ^ 2)) *
          ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1) := by
    intro i
    rw [← neg_one_smul ℝ, smul_smul, neg_one_mul]
    exact sigmaPoint_perturbedPrediction_quadModel hn hα β hxD θBar x i _
  simp_rw [h0, hpos, hneg]
  have hpair : ∀ i : Fin n,
      Quadrature.sigmaPointWeight1 n κ *
        (quadModel α β x θBar +
          (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx,
            (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) * xDesign i k) +
          (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) *
            ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1)) +
      Quadrature.sigmaPointWeight1 n κ *
        (quadModel α β x θBar +
          (-Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx,
            (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) * xDesign i k) +
          ((-Quadrature.sigmaPointDelta n σ κ) ^ 2 / (2 * (n : ℝ) ^ 2)) *
            ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1)) =
      2 * Quadrature.sigmaPointWeight1 n κ *
        (quadModel α β x θBar +
          (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) *
            ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1)) := by
    intro i
    ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Quadrature.sigmaPointWeight0_def, Quadrature.sigmaPointWeight1_def,
    Quadrature.sigmaPointDelta_def, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (n : ℝ) + κ)]
  field_simp
  ring

/-- **Proposition 5 (Part II)**: Closed-form sigma-point prediction uncertainty
$V_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x) =
\frac{\sigma^2}{n}\left(1 + \sum_{k=1}^{d_x}
\left(x_k + \frac{\beta_k}{\alpha_k}(x_k^2 - 1)\bar{\theta}_k\right)^2\right)
+ \frac{\kappa}{n}\frac{\sigma^4}{4n^2}
\left(\sum_{k=1}^{d_x}\frac{\beta_k}{\alpha_k^2}(x_k^2 - 1)\right)^2$
(`\eqref{eq:sigma-point-prediction-uncertainty-quadratic-model}`). -/
theorem sigmaPoint_predictionUncertainty_quadModel {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θBar : Fin (dx + 1) → ℝ) (σ : ℝ) {κ : ℝ} (hκ : -(n : ℝ) < κ) (x : Fin dx → ℝ) :
    spPredictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) σ κ x =
      (σ ^ 2 / (n : ℝ)) *
        (1 + ∑ k : Fin dx, (x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ) ^ 2) +
      (κ / (n : ℝ)) * (σ ^ 4 / (4 * (n : ℝ) ^ 2)) *
        (∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1)) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnκ : (n : ℝ) + κ ≠ 0 := by linarith
  have hδ2 : Quadrature.sigmaPointDelta n σ κ ^ 2 = ((n : ℝ) + κ) * σ ^ 2 := by
    rw [Quadrature.sigmaPointDelta_def, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (n : ℝ) + κ)]
  let b : Fin dx → ℝ := fun k ↦ x k + (β k / α k) * (x k ^ 2 - 1) * θBar k.succ
  let S : ℝ := ∑ k : Fin dx, (β k / α k ^ 2) * (x k ^ 2 - 1)
  let φ : ℝ := (κ * σ ^ 2 / (2 * (n : ℝ) ^ 2)) * S
  let ψ : Fin n → ℝ := fun i ↦
    (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k)
  rw [spPredictionUncertainty_def, cubaturePredictionUncertainty_def, ← spExpectedPrediction_def,
    sigmaPoint_expectedPrediction_quadModel hn hα β hxD θBar σ hκ x,
    Quadrature.CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Quadrature.sigmaPointRule_weights_none, Quadrature.sigmaPointRule_nodes_none,
    Quadrature.sigmaPointRule_weights_some, Quadrature.sigmaPointRule_nodes_some,
    ite_true, Bool.false_eq_true, ite_false]
  have h0 : (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
      (stackedModel (quadModel α β) xDesign θBar) x 0 -
      (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 =
      ((σ ^ 2 / (2 * (n : ℝ))) * S) ^ 2 := by
    rw [perturbedPrediction_def, add_zero, quadLsEstimate_stackedModel hn hα β hxD θBar]
    ring
  have hdiff_id : (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) -
      (σ ^ 2 / (2 * (n : ℝ))) = κ * σ ^ 2 / (2 * (n : ℝ) ^ 2) := by
    rw [hδ2]
    field_simp
    ring
  have hpos : ∀ i : Fin n,
      (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) x
        (Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1) -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 =
      (φ + ψ i) ^ 2 := by
    intro i
    rw [sigmaPoint_perturbedPrediction_quadModel hn hα β hxD θBar x i _]
    change (quadModel α β x θBar +
        (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) +
        (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) * S -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 = _
    have hlin : quadModel α β x θBar +
        (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) +
        (Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) * S -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S) =
        ((Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) -
          (σ ^ 2 / (2 * (n : ℝ)))) * S +
        (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) := by
      ring
    rw [hlin, hdiff_id]
  have hneg : ∀ i : Fin n,
      (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) x
        (-(Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1)) -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 =
      (φ - ψ i) ^ 2 := by
    intro i
    rw [← neg_one_smul ℝ, smul_smul, neg_one_mul,
      sigmaPoint_perturbedPrediction_quadModel hn hα β hxD θBar x i _]
    change (quadModel α β x θBar +
        (-Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) +
        ((-Quadrature.sigmaPointDelta n σ κ) ^ 2 / (2 * (n : ℝ) ^ 2)) * S -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 = _
    have hlin : quadModel α β x θBar +
        (-Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) +
        ((-Quadrature.sigmaPointDelta n σ κ) ^ 2 / (2 * (n : ℝ) ^ 2)) * S -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S) =
        ((Quadrature.sigmaPointDelta n σ κ ^ 2 / (2 * (n : ℝ) ^ 2)) -
          (σ ^ 2 / (2 * (n : ℝ)))) * S -
        (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) * (1 + ∑ k : Fin dx, b k * xDesign i k) := by
      ring
    rw [hlin, hdiff_id]
  change Quadrature.sigmaPointWeight0 n κ *
      (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θBar) x 0 -
        (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 +
    ∑ i : Fin n,
      (Quadrature.sigmaPointWeight1 n κ *
        (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
          (stackedModel (quadModel α β) xDesign θBar) x
          (Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1) -
          (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2 +
       Quadrature.sigmaPointWeight1 n κ *
        (perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
          (stackedModel (quadModel α β) xDesign θBar) x
          (-(Quadrature.sigmaPointDelta n σ κ • EuclideanSpace.single i 1)) -
          (quadModel α β x θBar + (σ ^ 2 / (2 * (n : ℝ))) * S)) ^ 2) = _
  simp_rw [h0, hpos, hneg]
  have hpair : ∀ i : Fin n,
      Quadrature.sigmaPointWeight1 n κ * (φ + ψ i) ^ 2 +
        Quadrature.sigmaPointWeight1 n κ * (φ - ψ i) ^ 2 =
      2 * Quadrature.sigmaPointWeight1 n κ * (φ ^ 2 + ψ i ^ 2) := fun i ↦ by ring
  simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum_ψ : ∑ i : Fin n, ψ i ^ 2 =
      (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) ^ 2 *
        ((n : ℝ) * (1 + ∑ k : Fin dx, b k ^ 2)) := by
    have hsq : ∀ i : Fin n,
        ψ i ^ 2 = (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) ^ 2 *
          (1 + 2 * ∑ k : Fin dx, b k * xDesign i k +
            ∑ k : Fin dx, ∑ l : Fin dx, b k * b l * (xDesign i k * xDesign i l)) := by
      intro i
      dsimp only [ψ]
      rw [mul_pow]
      congr 1
      have hsq1 : (1 + ∑ k : Fin dx, b k * xDesign i k) ^ 2 =
          1 + 2 * ∑ k : Fin dx, b k * xDesign i k +
            (∑ k : Fin dx, b k * xDesign i k) * (∑ l : Fin dx, b l * xDesign i l) := by ring
      rw [hsq1]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hsq, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hlin0 : ∑ i : Fin n, ∑ k : Fin dx, b k * xDesign i k = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← Finset.mul_sum, hxD.2.1 k, mul_zero]
    rw [hlin0, mul_zero, add_zero]
    rw [Finset.sum_comm]
    have hdiag : ∀ k : Fin dx,
        ∑ i : Fin n, ∑ l : Fin dx, b k * b l * (xDesign i k * xDesign i l) =
          (n : ℝ) * b k ^ 2 := by
      intro k
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin dx,
          ∑ i : Fin n, b k * b l * (xDesign i k * xDesign i l) =
            if k = l then (n : ℝ) * b k ^ 2 else 0 := by
        intro l
        rw [← Finset.mul_sum, hxD.2.2 k l]
        split_ifs with hkl
        · subst hkl; ring
        · ring
      simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun k _ ↦ hdiag k, ← Finset.mul_sum]
    ring
  rw [hsum_ψ]
  dsimp only [φ]
  simp only [Quadrature.sigmaPointWeight0_def, Quadrature.sigmaPointWeight1_def]
  have hexpand :
      κ / ((n : ℝ) + κ) * ((σ ^ 2 / (2 * (n : ℝ))) * S) ^ 2 +
        2 * (1 / (2 * ((n : ℝ) + κ))) *
          ((n : ℝ) * ((κ * σ ^ 2 / (2 * (n : ℝ) ^ 2)) * S) ^ 2 +
            (Quadrature.sigmaPointDelta n σ κ / (n : ℝ)) ^ 2 *
              ((n : ℝ) * (1 + ∑ k : Fin dx, b k ^ 2))) =
      (Quadrature.sigmaPointDelta n σ κ ^ 2 / (((n : ℝ) + κ) * (n : ℝ))) *
        (1 + ∑ k : Fin dx, b k ^ 2) +
      (κ * (σ ^ 2 / (2 * (n : ℝ))) ^ 2 / ((n : ℝ) + κ) +
        (n : ℝ) * (κ * σ ^ 2 / (2 * (n : ℝ) ^ 2)) ^ 2 / ((n : ℝ) + κ)) * S ^ 2 := by
    field_simp
    ring
  rw [hexpand, hδ2]
  simp only [b, S]
  field_simp
  ring

/-! ### 2. Exactness of McNamee–Stenger & Lu–Darmofal and Strict Ordering (Corollary 6) -/

/-- The degree-$2$ multivariate polynomial $P(z) \in \mathbb{R}[z_1, \dots, z_n]$ representing
$z \mapsto f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}^* + z))$
(`\eqref{eq:ms-and-ld-exact,step3.1}`). -/
def quadPerturbedPoly {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (θStar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (quadModel α β x θStar) +
    MvPolynomial.C (1 / (n : ℝ)) * ∑ i : Fin n, MvPolynomial.X i +
    MvPolynomial.C (1 / (n : ℝ)) * ∑ k : Fin dx,
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) *
        MvPolynomial.C (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) +
    MvPolynomial.C (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2 *
        MvPolynomial.C ((β k / α k ^ 2) * (x k ^ 2 - 1))

/-- Definitional unfolding of `quadPerturbedPoly`. -/
theorem quadPerturbedPoly_def {n dx : ℕ} (α β : Fin dx → ℝ) (xDesign : Fin n → Fin dx → ℝ)
    (θStar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) :
    quadPerturbedPoly α β xDesign θStar x =
      MvPolynomial.C (quadModel α β x θStar) +
        MvPolynomial.C (1 / (n : ℝ)) * ∑ i : Fin n, MvPolynomial.X i +
        MvPolynomial.C (1 / (n : ℝ)) * ∑ k : Fin dx,
          (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) *
            MvPolynomial.C (x k + (β k / α k) * (x k ^ 2 - 1) * θStar k.succ) +
        MvPolynomial.C (1 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx,
          (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i) ^ 2 *
            MvPolynomial.C ((β k / α k ^ 2) * (x k ^ 2 - 1)) :=
  rfl

/-- `quadPerturbedPoly` has total degree at most `2`. -/
theorem totalDegree_quadPerturbedPoly_le_two {n dx : ℕ} (α β : Fin dx → ℝ)
    (xDesign : Fin n → Fin dx → ℝ) (θStar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) :
    (quadPerturbedPoly α β xDesign θStar x).totalDegree ≤ 2 := by
  have hsum_deg : ∀ {m : ℕ} (s : Finset (Fin m)) (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ),
      (∀ i ∈ s, (g i).totalDegree ≤ d) → (∑ i ∈ s, g i).totalDegree ≤ d := by
    intro m s g d hg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, MvPolynomial.totalDegree_zero, zero_le]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hg a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
  have hC : ∀ c : ℝ, (MvPolynomial.C c : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := fun c ↦ by
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2
  have hX : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := fun i ↦ by
    rw [MvPolynomial.totalDegree_X]
  have hlin : ∀ k : Fin dx,
      (∑ i : Fin n, MvPolynomial.C (xDesign i k) * MvPolynomial.X i).totalDegree ≤ 1 := by
    intro k
    refine hsum_deg _ _ 1 fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hX i
  rw [quadPerturbedPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hC _) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine hsum_deg _ _ 2 fun i _ ↦ ?_
      exact (hX i).trans (by decide)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine hsum_deg _ _ 2 fun k _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      exact (hlin k).trans (by decide)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine hsum_deg _ _ 2 fun k _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by have := hlin k; omega)

/-- Pointwise evaluation of `quadPerturbedPoly` equals `perturbedPrediction` for `quadModel`. -/
theorem eval_quadPerturbedPoly {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (x : Fin dx → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    perturbedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
      (stackedModel (quadModel α β) xDesign θStar) x z =
      MvPolynomial.eval (fun i ↦ z i) (quadPerturbedPoly α β xDesign θStar x) := by
  rw [perturbedPrediction_def, quadModel_quadLsEstimate_add_eq hn hα β hxD θStar x z]
  simp [quadPerturbedPoly_def]

/-- **Corollary 6 (Part Ia)**: Under noise-free observations $\tilde{y} = \tilde{y}^*$, the
McNamee–Stenger cubature rule ($2n^2 + 1$ points) reproduces both `expectedPrediction` and
`predictionUncertainty` of `quadModel` **without approximation error**
(`\eqref{eq:mcnamee-stenger-and-lu-darmofal-are-exact}`). -/
theorem quadModel_ms_eq_exact {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (σ : ℝ) (x : Fin dx → ℝ) :
    msExpectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θStar) σ x =
      expectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x ∧
    msPredictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θStar) σ x =
      predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x :=
  cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly
    (Quadrature.mcNameeStengerRule n σ) (quadModel α β) (quadLsEstimate α β)
    xDesign θStar σ x (quadPerturbedPoly α β xDesign θStar x)
    (totalDegree_quadPerturbedPoly_le_two α β xDesign θStar x)
    (eval_quadPerturbedPoly hn hα β hxD θStar x)
    (Quadrature.isExactOfDegree_mcNameeStengerRule n σ)

/-- **Corollary 6 (Part Ib)**: Under noise-free observations $\tilde{y} = \tilde{y}^*$, for
$n \ge 2$ the Lu–Darmofal cubature rule ($n^2 + 3n + 3$ points) reproduces both
`expectedPrediction` and `predictionUncertainty` of `quadModel` **without approximation error**
(`\eqref{eq:mcnamee-stenger-and-lu-darmofal-are-exact}`). -/
theorem quadModel_ld_eq_exact {n dx : ℕ} (hn2 : 2 ≤ n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) (σ : ℝ) (x : Fin dx → ℝ) :
    ldExpectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θStar) σ x =
      expectedPrediction (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x ∧
    ldPredictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign
        (stackedModel (quadModel α β) xDesign θStar) σ x =
      predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x :=
  cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly
    (Quadrature.luDarmofalRule n σ) (quadModel α β) (quadLsEstimate α β)
    xDesign θStar σ x (quadPerturbedPoly α β xDesign θStar x)
    (totalDegree_quadPerturbedPoly_le_two α β xDesign θStar x)
    (eval_quadPerturbedPoly (by omega) hα β hxD θStar x)
    (Quadrature.isExactOfDegree_luDarmofalRule n hn2 σ)

/-- **Corollary 6 (Part II)**: Whenever $\kappa > 2n$, $\sigma > 0$, all quadratic coefficients
$\beta_k$ are strictly positive or all strictly negative, and observations are noise-free
($\bar{\theta} = \hat{\theta}_f(\tilde{x}, \tilde{y}^*) = \theta^*$), the linearization
approximation strictly underestimates and the sigma-point approximation strictly overestimates
the exact prediction uncertainty at every non-corner input
$x \in [-1, 1]^{d_x} \setminus \{-1, 1\}^{d_x}$:
$V_{\tilde{x}, \tilde{y}}^{\mathrm{LIN}}(x) <$
$V_{\tilde{x}}(x) < V_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x)$
(see
`\eqref{eq:sigma-point-uncertainty-between-linearized-and-exact-uncertainty-multivariate}`).
-/
theorem quadModel_lin_lt_exact_lt_sp {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) {β : Fin dx → ℝ}
    (hβ : (∀ k, 0 < β k) ∨ (∀ k, β k < 0))
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) {σ : ℝ} (hσ : 0 < σ) {κ : ℝ} (hκ : 2 * (n : ℝ) < κ)
    {x : Fin dx → ℝ} (hx_in : x ∈ quadInputSpace dx) (hx_nc : x ∉ quadCorners dx) :
    let θBar := quadLsEstimate α β xDesign (stackedModel (quadModel α β) xDesign θStar)
    linearizedPredictionUncertainty (quadModelParamGrad α β) xDesign θBar σ x <
        predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x ∧
      predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x <
        spPredictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign
          (stackedModel (quadModel α β) xDesign θBar) σ κ x := by
  intro θBar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hθBar : θBar = θStar := quadLsEstimate_stackedModel hn hα β hxD θStar
  have hκ_gt : -(n : ℝ) < κ := by linarith
  rw [linearized_predictionUncertainty_quadModel hn hα β hxD θBar hσ.ne' x,
    exact_predictionUncertainty_quadModel hn hα β hxD θStar σ x,
    sigmaPoint_predictionUncertainty_quadModel hn hα β hxD θBar σ hκ_gt x, hθBar]
  let a : Fin dx → ℝ := fun k ↦ (β k / α k ^ 2) * (x k ^ 2 - 1)
  have hx_nonpos : ∀ k : Fin dx, x k ^ 2 - 1 ≤ 0 := by
    intro k
    have hk := hx_in k (Set.mem_univ k)
    nlinarith [hk.1, hk.2]
  have hex_neg : ∃ k0 : Fin dx, x k0 ^ 2 - 1 < 0 := by
    by_contra hall
    push Not at hall
    apply hx_nc
    intro k _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hge := hall k
    have hle := hx_nonpos k
    have hsq1 : x k ^ 2 = 1 := by linarith
    have hfac : (x k + 1) * (x k - 1) = 0 := by
      linarith [show (x k + 1) * (x k - 1) = x k ^ 2 - 1 by ring]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have ha_same_sign : ∀ k l : Fin dx, 0 ≤ a k * a l := by
    intro k l
    rcases hβ with hβpos | hβneg
    · have hak : a k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hβpos k).le (sq_nonneg _)) (hx_nonpos k)
      have hal : a l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hβpos l).le (sq_nonneg _)) (hx_nonpos l)
      exact mul_nonneg_of_nonpos_of_nonpos hak hal
    · have hak : 0 ≤ a k := mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (hβneg k).le (sq_nonneg _)) (hx_nonpos k)
      have hal : 0 ≤ a l := mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (hβneg l).le (sq_nonneg _)) (hx_nonpos l)
      exact mul_nonneg hak hal
  have hsum_sq_pos : 0 < ∑ k : Fin dx, a k ^ 2 := by
    rcases hex_neg with ⟨k0, hk0⟩
    have hak0_ne : a k0 ≠ 0 := by
      have hβk0 : β k0 ≠ 0 := by
        rcases hβ with hβpos | hβneg
        · exact (hβpos k0).ne'
        · exact (hβneg k0).ne
      exact mul_ne_zero (div_ne_zero hβk0 (pow_ne_zero 2 (hα k0))) hk0.ne
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (a k))
      ⟨k0, Finset.mem_univ k0, sq_pos_of_ne_zero hak0_ne⟩
  have hsq_sum_ge : ∑ k : Fin dx, a k ^ 2 ≤ (∑ k : Fin dx, a k) ^ 2 := by
    have hexp : (∑ k : Fin dx, a k) ^ 2 =
        ∑ k : Fin dx, a k ^ 2 +
          ∑ k : Fin dx, ∑ l ∈ Finset.univ.erase k, a k * a l := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ (fun l ↦ a k * a l) (Finset.mem_univ k), sq]
    rw [hexp]
    have hcross : 0 ≤ ∑ k : Fin dx, ∑ l ∈ Finset.univ.erase k, a k * a l :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ha_same_sign k l
    linarith
  have hκ_ineq : ∑ k : Fin dx, a k ^ 2 < (κ / (2 * (n : ℝ))) * (∑ k : Fin dx, a k) ^ 2 := by
    have h1 : 1 < κ / (2 * (n : ℝ)) := (one_lt_div (by positivity)).mpr hκ
    have hsq_pos : 0 < (∑ k : Fin dx, a k) ^ 2 := lt_of_lt_of_le hsum_sq_pos hsq_sum_ge
    nlinarith
  have hcoeff_pos : 0 < σ ^ 4 / (2 * (n : ℝ) ^ 2) := by positivity
  have hasq : ∀ k : Fin dx, a k ^ 2 = (β k ^ 2 / α k ^ 4) * (x k ^ 2 - 1) ^ 2 := by
    intro k; simp only [a]; ring
  refine ⟨?_, ?_⟩
  · have hdiff1 : 0 < (σ ^ 4 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx, a k ^ 2 :=
      mul_pos hcoeff_pos hsum_sq_pos
    simp_rw [hasq] at hdiff1
    linarith
  · have hdiff2 :
        (σ ^ 4 / (2 * (n : ℝ) ^ 2)) * ∑ k : Fin dx, a k ^ 2 <
          (κ / (n : ℝ)) * (σ ^ 4 / (4 * (n : ℝ) ^ 2)) * (∑ k : Fin dx, a k) ^ 2 := by
      have hrew : (κ / (n : ℝ)) * (σ ^ 4 / (4 * (n : ℝ) ^ 2)) * (∑ k : Fin dx, a k) ^ 2 =
          (σ ^ 4 / (2 * (n : ℝ) ^ 2)) * ((κ / (2 * (n : ℝ))) * (∑ k : Fin dx, a k) ^ 2) := by
        field_simp
        ring
      rw [hrew]
      exact mul_lt_mul_of_pos_left hκ_ineq hcoeff_pos
    simp_rw [hasq] at hdiff2
    linarith

/-- On every corner $x \in \{-1, 1\}^{d_x}$ of the input hypercube, $x_k^2 - 1 = 0$, so all
uncertainty measures (`LIN`, `SP`, `MS`, `LD`, and exact) coincide at $\sigma^2 (1 + d_x) / n$. -/
theorem quadModel_lin_eq_exact_eq_sp_on_corners {n dx : ℕ} (hn : 0 < n)
    {α : Fin dx → ℝ} (hα : ∀ k, α k ≠ 0) (β : Fin dx → ℝ)
    {xDesign : Fin n → Fin dx → ℝ} (hxD : IsOrthogonalCornerDesign xDesign)
    (θStar : Fin (dx + 1) → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {κ : ℝ} (hκ : -(n : ℝ) < κ)
    {x : Fin dx → ℝ} (hx : x ∈ quadCorners dx) :
    let θBar := quadLsEstimate α β xDesign (stackedModel (quadModel α β) xDesign θStar)
    linearizedPredictionUncertainty (quadModelParamGrad α β) xDesign θBar σ x =
        predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x ∧
      predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x =
        spPredictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign
          (stackedModel (quadModel α β) xDesign θBar) σ κ x ∧
      predictionUncertainty (quadModel α β) (quadLsEstimate α β) xDesign θStar σ x =
        (σ ^ 2 / (n : ℝ)) * (1 + (dx : ℝ)) := by
  intro θBar
  have hx2 : ∀ k : Fin dx, x k ^ 2 = 1 := by
    intro k
    rcases hx k (Set.mem_univ k) with hk | hk <;> rw [hk] <;> norm_num
  rw [linearized_predictionUncertainty_quadModel hn hα β hxD θBar hσ x,
    exact_predictionUncertainty_quadModel hn hα β hxD θStar σ x,
    sigmaPoint_predictionUncertainty_quadModel hn hα β hxD θBar σ hκ x]
  simp [hx2]

/-! ### 3. Section 3.1 Validation Benchmark Specialization -/

/-- Specialization of Corollary 6 to the 2D validation benchmark
(`\eqref{eq:model-coefficients-validation}`–`\eqref{eq:factorial-design-for-validation}`): on
`validationFactorialDesign` ($n = 8$, $d_x = 2$) with $\alpha_k = \beta_k = 1$,
$\theta^* = \mathrm{validationThetaStar}$, and $\sigma = 0.1$, Lu–Darmofal cubature has zero
approximation error on all of $[-1, 1]^2$, while linearization strictly underestimates the exact
uncertainty on $[-1, 1]^2 \setminus \{-1, 1\}^2$. -/
theorem validationBenchmark_luDarmofal_exact :
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let yStar := stackedModel (quadModel α β) validationFactorialDesign validationThetaStar
    (∀ x ∈ quadInputSpace 2,
      localUncertaintyError
        (ldPredictionUncertainty (quadModel α β) (quadLsEstimate α β)
          validationFactorialDesign yStar validationSigma)
        (predictionUncertainty (quadModel α β) (quadLsEstimate α β)
          validationFactorialDesign validationThetaStar validationSigma) x = 0) ∧
    (∀ x ∈ quadInputSpace 2, x ∉ quadCorners 2 →
      linearizedPredictionUncertainty (quadModelParamGrad α β) validationFactorialDesign
        (quadLsEstimate α β validationFactorialDesign yStar) validationSigma x <
      predictionUncertainty (quadModel α β) (quadLsEstimate α β)
        validationFactorialDesign validationThetaStar validationSigma x) := by
  intro α β yStar
  have hn : 0 < 8 := by decide
  have hn2 : 2 ≤ 8 := by decide
  have hα : ∀ k : Fin 2, α k ≠ 0 := fun _ ↦ one_ne_zero
  have hxD : IsOrthogonalCornerDesign validationFactorialDesign :=
    isOrthogonalCornerDesign_validationFactorialDesign
  refine ⟨fun x _ ↦ ?_, fun x hx_in hx_nc ↦ ?_⟩
  · dsimp only [yStar]
    rw [localUncertaintyError_def]
    dsimp only
    rw [(quadModel_ld_eq_exact hn2 hα β hxD validationThetaStar validationSigma x).2,
      sub_self, abs_zero]
  · have hσ : 0 < validationSigma := by
      rw [validationSigma_def]; norm_num
    have hκ : 2 * (8 : ℝ) < 17 := by norm_num
    exact (quadModel_lin_lt_exact_lt_sp hn hα (Or.inl fun _ ↦ zero_lt_one) hxD
      validationThetaStar hσ hκ hx_in hx_nc).1

end Papers.arxiv_2409_08756

end

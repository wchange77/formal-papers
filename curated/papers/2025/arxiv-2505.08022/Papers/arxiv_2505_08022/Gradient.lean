module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2505_08022.Regularizer

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fréchet Gradient of the Spectral Robustness Regularizer

This module formalizes Proposition 1 (`\label{prop:grad_regularizer}`) in Section 4 and Appendix C
and the gradient bounds used in Proposition 3 of Schotthöfer, Yang, and Schnake
(`arXiv:2505.08022v1`):

- For $\mathcal{Q}(S) = \mathcal{R}(S)^2$, $\nabla \mathcal{Q}(S) = 4 S (S^\top S - \alpha_S^2 I_r)$
  for every $S \in \mathbb{R}^{r \times r}$ with $r > 0$.
- Whenever $\mathcal{R}(S) \neq 0$ (and $r > 0$), $\mathcal{R}$ is Fréchet differentiable at $S$
  with Frobenius gradient
  $$\nabla \mathcal{R}(S) = \frac{2 S (S^\top S - \alpha_S^2 I_r)}{\mathcal{R}(S)}.$$
- We also prove the Euler/monotonicity inner-product identity
  $\langle \nabla \mathcal{R}(S), S \rangle_F = 2 \mathcal{R}(S)$
  (`\label{eqn:stability_estimate:3}`) and the norm bound
  $\|\nabla \mathcal{R}(S)\|_F \le 2 \|S\|_F$ (`\label{eqn:stability_estimate:4}`).

## Main declarations

- `Papers.«arxiv-2505.08022».gradRegularizerSq`: $4 S (S^\top S - \alpha_S^2 I_r)$.
- `Papers.«arxiv-2505.08022».gradRegularizer`: $2 S (S^\top S - \alpha_S^2 I_r) / \mathcal{R}(S)$.
- `Papers.«arxiv-2505.08022».hasGradientAt_robustnessRegularizerSq`: Frobenius gradient
  of $\mathcal{Q} = \mathcal{R}^2$ everywhere (`0 < r`).
- `Papers.«arxiv-2505.08022».hasGradientAt_robustnessRegularizer`: Frobenius gradient
  of $\mathcal{R}$ wherever $\mathcal{R}(S) \neq 0$.
- `Papers.«arxiv-2505.08022».gradient_robustnessRegularizer_eq`: `gradient` formula
  for $\mathcal{R}$.
- `Papers.«arxiv-2505.08022».inner_gradRegularizer_self`,
  `Papers.«arxiv-2505.08022».inner_gradient_robustnessRegularizer_self`:
  $\langle \nabla \mathcal{R}(S), S \rangle_F = 2 \mathcal{R}(S)$.
- `Papers.«arxiv-2505.08022».norm_gradRegularizer_le`,
  `Papers.«arxiv-2505.08022».norm_gradient_robustnessRegularizer_le`:
  $\|\nabla \mathcal{R}(S)\|_F \le 2 \|S\|_F$.

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 4, Proposition 1 (`\label{prop:grad_regularizer}`, lines 261–264) and Appendix C
    (`\label{eqn:grad_regularizer:2}`–`\label{eqn:grad_regularizer:5}`, lines 954–983):
    `hasGradientAt_robustnessRegularizerSq`, `hasGradientAt_robustnessRegularizer`,
    `gradient_robustnessRegularizer_eq`.
  - Appendix C (`\label{eqn:stability_estimate:3}`, `\label{eqn:stability_estimate:4}`,
    lines 1030–1039): `inner_gradRegularizer_self`, `inner_gradient_robustnessRegularizer_self`,
    `norm_gradRegularizer_le`, `norm_gradient_robustnessRegularizer_le`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section GradDefs

/-- Gradient of the squared robustness regularizer $\mathcal{Q}(S) = \mathcal{R}(S)^2$:
$\nabla \mathcal{Q}(S) = 4 S (S^\top S - \alpha_S^2 I_r)$. -/
noncomputable def gradRegularizerSq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (4 : ℝ) • (S * residualMatrix S)

theorem gradRegularizerSq_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    gradRegularizerSq S = (4 : ℝ) • (S * residualMatrix S) := by rfl

/-- Closed-form Frobenius gradient expression for $\mathcal{R}(S)$:
$\nabla \mathcal{R}(S) = 2 S (S^\top S - \alpha_S^2 I_r) / \mathcal{R}(S)$. -/
noncomputable def gradRegularizer {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  ((2 : ℝ) / robustnessRegularizer S) • (S * residualMatrix S)

theorem gradRegularizer_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    gradRegularizer S = ((2 : ℝ) / robustnessRegularizer S) • (S * residualMatrix S) := by rfl

@[simp]
theorem gradRegularizerSq_zero {r : ℕ} :
    gradRegularizerSq (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [gradRegularizerSq_def]

@[simp]
theorem gradRegularizer_zero {r : ℕ} :
    gradRegularizer (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [gradRegularizer_def]

end GradDefs

section FrechetDerivative

/-- First-order directional variation of `residualMatrix` at `S` along `Z`. -/
private noncomputable def residualDeriv1 {r : ℕ} (S Z : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Sᵀ * Z + Zᵀ * S - ((2 / (r : ℝ)) * ⟪S, Z⟫_ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)

/-- Second-order remainder of `residualMatrix (S + Z)` along `Z`. -/
private noncomputable def residualRem2 {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Zᵀ * Z - ((1 / (r : ℝ)) * ‖Z‖ ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)

private lemma residualMatrix_add {r : ℕ} (S Z : Matrix (Fin r) (Fin r) ℝ) :
    residualMatrix (S + Z) = residualMatrix S + residualDeriv1 S Z + residualRem2 Z := by
  have hsq : ‖S + Z‖ ^ 2 = ‖S‖ ^ 2 + 2 * ⟪S, Z⟫_ℝ + ‖Z‖ ^ 2 := by
    simpa only [real_inner_comm] using @norm_add_sq_real _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace S Z
  ext i j
  simp only [residualMatrix_def, residualDeriv1, residualRem2, alphaSq_def, hsq,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  have hsum : ∀ k : Fin r, (S k i + Z k i) * (S k j + Z k j) =
      S k i * S k j + (S k i * Z k j + Z k i * S k j) + Z k i * Z k j := fun k ↦ by ring
  simp_rw [hsum, Finset.sum_add_distrib]
  ring

private lemma norm_residualDeriv1_le {r : ℕ} (S Z : Matrix (Fin r) (Fin r) ℝ) :
    ‖residualDeriv1 S Z‖ ≤
      (2 * ‖S‖ + (2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ := by
  have h1 : ‖Sᵀ * Z + Zᵀ * S‖ ≤ 2 * ‖S‖ * ‖Z‖ := by
    calc
      ‖Sᵀ * Z + Zᵀ * S‖ ≤ ‖Sᵀ * Z‖ + ‖Zᵀ * S‖ := norm_add_le _ _
      _ ≤ ‖Sᵀ‖ * ‖Z‖ + ‖Zᵀ‖ * ‖S‖ := add_le_add (frobenius_norm_mul_le _ _)
          (frobenius_norm_mul_le _ _)
      _ = ‖S‖ * ‖Z‖ + ‖Z‖ * ‖S‖ := by
          rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
      _ = 2 * ‖S‖ * ‖Z‖ := by ring
  have h2 : ‖((2 / (r : ℝ)) * ⟪S, Z⟫_ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤
      ((2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiv_nonneg : (0 : ℝ) ≤ 2 / (r : ℝ) := by positivity
    calc
      |(2 / (r : ℝ)) * ⟪S, Z⟫_ℝ| * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖
        = (2 / (r : ℝ)) * |⟪S, Z⟫_ℝ| * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := by
          rw [abs_mul, abs_of_nonneg hdiv_nonneg]
      _ ≤ (2 / (r : ℝ)) * (‖S‖ * ‖Z‖) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := by
          gcongr
          exact abs_real_inner_le_norm S Z
      _ = ((2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ := by ring
  calc
    ‖residualDeriv1 S Z‖ ≤ ‖Sᵀ * Z + Zᵀ * S‖ +
        ‖((2 / (r : ℝ)) * ⟪S, Z⟫_ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖S‖ * ‖Z‖ +
        ((2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ := add_le_add h1 h2
    _ = (2 * ‖S‖ + (2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ := by ring

private lemma norm_residualRem2_le {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ) :
    ‖residualRem2 Z‖ ≤ (1 + (1 / (r : ℝ)) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ ^ 2 := by
  have h1 : ‖Zᵀ * Z‖ ≤ ‖Z‖ ^ 2 := by
    calc
      ‖Zᵀ * Z‖ ≤ ‖Zᵀ‖ * ‖Z‖ := frobenius_norm_mul_le _ _
      _ = ‖Z‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]
  have h2 : ‖((1 / (r : ℝ)) * ‖Z‖ ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ =
      ((1 / (r : ℝ)) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  calc
    ‖residualRem2 Z‖ ≤ ‖Zᵀ * Z‖ +
        ‖((1 / (r : ℝ)) * ‖Z‖ ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ := norm_sub_le _ _
    _ ≤ ‖Z‖ ^ 2 + ((1 / (r : ℝ)) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ ^ 2 :=
        add_le_add h1 h2.le
    _ = (1 + (1 / (r : ℝ)) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖Z‖ ^ 2 := by ring

private lemma two_inner_residualMatrix_residualDeriv1 {r : ℕ} (hr : 0 < r)
    (S Z : Matrix (Fin r) (Fin r) ℝ) :
    2 * ⟪residualMatrix S, residualDeriv1 S Z⟫_ℝ = ⟪gradRegularizerSq S, Z⟫_ℝ := by
  let W : Matrix (Fin r) (Fin r) ℝ := residualMatrix S
  have hW_symm : Wᵀ = W := transpose_residualMatrix S
  have h1 : ⟪W, Sᵀ * Z⟫_ℝ = ⟪S * W, Z⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_mul_left, Matrix.transpose_transpose,
      real_inner_comm]
  have h2 : ⟪W, Zᵀ * S⟫_ℝ = ⟪S * W, Z⟫_ℝ := by
    have h2a : ⟪W, Zᵀ * S⟫_ℝ = ⟪W * Sᵀ, Zᵀ⟫_ℝ := by
      rw [real_inner_comm, frobenius_inner_mul_right, real_inner_comm]
    have h2b : ⟪W * Sᵀ, Zᵀ⟫_ℝ = ⟪(W * Sᵀ)ᵀ, Z⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [h2a, h2b, Matrix.transpose_mul, Matrix.transpose_transpose, hW_symm]
  have h3 : ⟪W, (1 : Matrix (Fin r) (Fin r) ℝ)⟫_ℝ = 0 := inner_residualMatrix_one hr S
  have h4 : ⟪(4 : ℝ) • (S * W), Z⟫_ℝ = 4 * ⟪S * W, Z⟫_ℝ := by
    simpa using Matrix.frobenius_inner_smul_left (4 : ℝ) (S * W) Z
  have hlin : ⟪W, residualDeriv1 S Z⟫_ℝ =
      ⟪W, Sᵀ * Z⟫_ℝ + ⟪W, Zᵀ * S⟫_ℝ -
        ((2 / (r : ℝ)) * ⟪S, Z⟫_ℝ) * ⟪W, (1 : Matrix (Fin r) (Fin r) ℝ)⟫_ℝ := by
    rw [residualDeriv1, inner_sub_right, inner_add_right, frobenius_inner_smul_right]
  rw [hlin, h1, h2, h3, gradRegularizerSq_def, h4]
  ring

/-- Fréchet gradient of `robustnessRegularizerSq`: for `0 < r`,
`HasGradientAt robustnessRegularizerSq (gradRegularizerSq S) S`. -/
theorem hasGradientAt_robustnessRegularizerSq {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    HasGradientAt (robustnessRegularizerSq (r := r)) (gradRegularizerSq S) S := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let W : Matrix (Fin r) (Fin r) ℝ := residualMatrix S
  let c₁ : ℝ := 2 * ‖S‖ + (2 / (r : ℝ)) * ‖S‖ * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖
  let c₂ : ℝ := 1 + (1 / (r : ℝ)) * ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  let K : ℝ := 2 * ‖W‖ * c₂ + (c₁ + c₂) ^ 2
  have hK : 0 ≤ K := by positivity
  have hrem_eq : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      robustnessRegularizerSq (S + Z) - robustnessRegularizerSq S -
        ⟪gradRegularizerSq S, Z⟫_ℝ =
      2 * ⟪W, residualRem2 Z⟫_ℝ + ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2 := fun Z ↦ by
    have hsq : ‖W + (residualDeriv1 S Z + residualRem2 Z)‖ ^ 2 =
        ‖W‖ ^ 2 + 2 * ⟪W, residualDeriv1 S Z + residualRem2 Z⟫_ℝ +
          ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2 := by
      simpa only [real_inner_comm] using @norm_add_sq_real _
        Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace
        W (residualDeriv1 S Z + residualRem2 Z)
    rw [robustnessRegularizerSq_def, robustnessRegularizerSq_def,
      robustnessRegularizer_def, robustnessRegularizer_def,
      residualMatrix_add S Z, show residualMatrix S = W from rfl, add_assoc, hsq,
      inner_add_right, mul_add, two_inner_residualMatrix_residualDeriv1 hr S Z]
    ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let δ : ℝ := min 1 (ε / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin r) (Fin r) ℝ) hδ] with Z hZ
  rw [mem_ball_zero_iff] at hZ
  have hZ1 : ‖Z‖ ≤ 1 := (hZ.trans_le (min_le_left _ _)).le
  have hZε : ‖Z‖ ≤ ε / (K + 1) := (hZ.trans_le (min_le_right _ _)).le
  have hD1 : ‖residualDeriv1 S Z‖ ≤ c₁ * ‖Z‖ := norm_residualDeriv1_le S Z
  have hD2 : ‖residualRem2 Z‖ ≤ c₂ * ‖Z‖ ^ 2 := norm_residualRem2_le Z
  have hD2_lin : ‖residualRem2 Z‖ ≤ c₂ * ‖Z‖ := by
    calc
      ‖residualRem2 Z‖ ≤ c₂ * ‖Z‖ ^ 2 := hD2
      _ = c₂ * ‖Z‖ * ‖Z‖ := by ring
      _ ≤ c₂ * 1 * ‖Z‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hZ1 hc₂) (norm_nonneg Z)
      _ = c₂ * ‖Z‖ := by ring
  have hsum : ‖residualDeriv1 S Z + residualRem2 Z‖ ≤ (c₁ + c₂) * ‖Z‖ := by
    calc
      ‖residualDeriv1 S Z + residualRem2 Z‖
        ≤ ‖residualDeriv1 S Z‖ + ‖residualRem2 Z‖ := norm_add_le _ _
      _ ≤ c₁ * ‖Z‖ + c₂ * ‖Z‖ := add_le_add hD1 hD2_lin
      _ = (c₁ + c₂) * ‖Z‖ := by ring
  have hinner : |2 * ⟪W, residualRem2 Z⟫_ℝ| ≤ 2 * ‖W‖ * c₂ * ‖Z‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |⟪W, residualRem2 Z⟫_ℝ|
        ≤ 2 * (‖W‖ * ‖residualRem2 Z‖) := by
          gcongr
          exact abs_real_inner_le_norm W (residualRem2 Z)
      _ ≤ 2 * (‖W‖ * (c₂ * ‖Z‖ ^ 2)) := by
          gcongr
      _ = 2 * ‖W‖ * c₂ * ‖Z‖ ^ 2 := by ring
  have hnormsq : ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2 ≤ (c₁ + c₂) ^ 2 * ‖Z‖ ^ 2 := by
    calc
      ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2
        ≤ ((c₁ + c₂) * ‖Z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = (c₁ + c₂) ^ 2 * ‖Z‖ ^ 2 := by ring
  rw [hrem_eq Z, Real.norm_eq_abs]
  calc
    |2 * ⟪W, residualRem2 Z⟫_ℝ + ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2|
      ≤ |2 * ⟪W, residualRem2 Z⟫_ℝ| + |‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2| :=
        abs_add_le _ _
    _ = |2 * ⟪W, residualRem2 Z⟫_ℝ| + ‖residualDeriv1 S Z + residualRem2 Z‖ ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg ‖residualDeriv1 S Z + residualRem2 Z‖)]
    _ ≤ 2 * ‖W‖ * c₂ * ‖Z‖ ^ 2 + (c₁ + c₂) ^ 2 * ‖Z‖ ^ 2 := add_le_add hinner hnormsq
    _ = K * ‖Z‖ * ‖Z‖ := by dsimp [K]; ring
    _ ≤ K * (ε / (K + 1)) * ‖Z‖ := by
        gcongr
    _ ≤ ε * ‖Z‖ := by
        gcongr
        have hK1 : 0 < K + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hK1]
        nlinarith

/-- Whenever `robustnessRegularizer S ≠ 0` (with `0 < r`), `robustnessRegularizer` has Frobenius
gradient `gradRegularizer S = 2 S (Sᵀ * S - α_S^2 I_r) / R(S)`. -/
theorem hasGradientAt_robustnessRegularizer {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hR : robustnessRegularizer S ≠ 0) :
    HasGradientAt (robustnessRegularizer (r := r)) (gradRegularizer S) S := by
  have hR_pos : 0 < robustnessRegularizer S :=
    lt_of_le_of_ne (robustnessRegularizer_nonneg S) (Ne.symm hR)
  have hQ_pos : 0 < robustnessRegularizerSq S := by
    rw [robustnessRegularizerSq_def]
    exact sq_pos_of_pos hR_pos
  have hQ_grad := hasGradientAt_robustnessRegularizerSq hr S
  have hsqrt : HasDerivAt Real.sqrt ((2 * Real.sqrt (robustnessRegularizerSq S))⁻¹)
      (robustnessRegularizerSq S) := by
    have h1 := (hasDerivAt_id (robustnessRegularizerSq S)).sqrt hQ_pos.ne'
    simpa only [id_eq, one_div] using h1
  have hcomp := hsqrt.comp_hasGradientAt hQ_grad
  have hfun : Real.sqrt ∘ (robustnessRegularizerSq (r := r)) = robustnessRegularizer := by
    ext X
    simp only [Function.comp_apply, robustnessRegularizerSq_def]
    exact Real.sqrt_sq (robustnessRegularizer_nonneg X)
  rw [hfun] at hcomp
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at hcomp ⊢
  have hsqrt_eq : Real.sqrt (robustnessRegularizerSq S) = robustnessRegularizer S := by
    rw [robustnessRegularizerSq_def]
    exact Real.sqrt_sq (robustnessRegularizer_nonneg S)
  refine hcomp.congr' (Filter.Eventually.of_forall fun Z ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 1
  rw [inner_smul_left, RCLike.conj_to_real, hsqrt_eq]
  have h4 : ⟪gradRegularizerSq S, Z⟫_ℝ = 4 * ⟪S * residualMatrix S, Z⟫_ℝ := by
    rw [gradRegularizerSq_def]
    simpa using Matrix.frobenius_inner_smul_left (4 : ℝ) (S * residualMatrix S) Z
  have h2 : ⟪gradRegularizer S, Z⟫_ℝ =
      (2 / robustnessRegularizer S) * ⟪S * residualMatrix S, Z⟫_ℝ := by
    rw [gradRegularizer_def]
    simpa using Matrix.frobenius_inner_smul_left (2 / robustnessRegularizer S)
      (S * residualMatrix S) Z
  rw [h4, h2]
  field_simp [hR]
  ring

/-- `gradient` identity for `robustnessRegularizer`: whenever `0 < r` and
`robustnessRegularizer S ≠ 0`, `gradient robustnessRegularizer S = gradRegularizer S`. -/
theorem gradient_robustnessRegularizer_eq {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hR : robustnessRegularizer S ≠ 0) :
    gradient (robustnessRegularizer (r := r)) S = gradRegularizer S :=
  (hasGradientAt_robustnessRegularizer hr hR).gradient

end FrechetDerivative

section GradientProperties

/-- Euler homogeneity / monotonicity inner product: for `0 < r` and any
`S : Matrix (Fin r) (Fin r) ℝ`, `⟪gradRegularizer S, S⟫_ℝ = 2 * robustnessRegularizer S`. -/
theorem inner_gradRegularizer_self {r : ℕ} (hr : 0 < r) (S : Matrix (Fin r) (Fin r) ℝ) :
    ⟪gradRegularizer S, S⟫_ℝ = 2 * robustnessRegularizer S := by
  by_cases hR : robustnessRegularizer S = 0
  · simp [gradRegularizer_def, hR]
  · rw [gradRegularizer_def]
    have hleft : ⟪(2 / robustnessRegularizer S) • (S * residualMatrix S), S⟫_ℝ =
        (2 / robustnessRegularizer S) * ⟪S * residualMatrix S, S⟫_ℝ := by
      simpa using Matrix.frobenius_inner_smul_left (2 / robustnessRegularizer S)
        (S * residualMatrix S) S
    rw [hleft, inner_mul_residualMatrix_self hr S]
    field_simp [hR]

/-- Sharp Frobenius norm bound for `S * residualMatrix S`:
for any `S : Matrix (Fin r) (Fin r) ℝ`,
`‖S * residualMatrix S‖ ≤ ‖S‖ * robustnessRegularizer S`. -/
theorem norm_mul_residualMatrix_le {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    ‖S * residualMatrix S‖ ≤ ‖S‖ * robustnessRegularizer S := by
  rw [robustnessRegularizer_def]
  exact frobenius_norm_mul_le S (residualMatrix S)

/-- Frobenius norm bound for `gradRegularizer`:
`‖gradRegularizer S‖ ≤ 2 * ‖S‖` for all `S : Matrix (Fin r) (Fin r) ℝ`. -/
theorem norm_gradRegularizer_le {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    ‖gradRegularizer S‖ ≤ 2 * ‖S‖ := by
  by_cases hR : robustnessRegularizer S = 0
  · simp [gradRegularizer_def, hR, norm_nonneg]
  · have hR_pos : 0 < robustnessRegularizer S :=
      lt_of_le_of_ne (robustnessRegularizer_nonneg S) (Ne.symm hR)
    rw [gradRegularizer_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (2 / robustnessRegularizer S) * ‖S * residualMatrix S‖
        ≤ (2 / robustnessRegularizer S) * (‖S‖ * robustnessRegularizer S) := by
          exact mul_le_mul_of_nonneg_left (norm_mul_residualMatrix_le S) (by positivity)
      _ = 2 * ‖S‖ := by field_simp [hR_pos.ne']

/-- Euler homogeneity / monotonicity inner product for the Fréchet `gradient` on the smooth locus
`robustnessRegularizer S ≠ 0`: `⟪gradient robustnessRegularizer S, S⟫_ℝ = 2 * R(S)`. -/
theorem inner_gradient_robustnessRegularizer_self {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hR : robustnessRegularizer S ≠ 0) :
    ⟪gradient (robustnessRegularizer (r := r)) S, S⟫_ℝ = 2 * robustnessRegularizer S := by
  rw [gradient_robustnessRegularizer_eq hr hR]
  exact inner_gradRegularizer_self hr S

/-- Frobenius norm bound for the Fréchet `gradient` on the smooth locus
`robustnessRegularizer S ≠ 0`: `‖gradient robustnessRegularizer S‖ ≤ 2 * ‖S‖`. -/
theorem norm_gradient_robustnessRegularizer_le {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hR : robustnessRegularizer S ≠ 0) :
    ‖gradient (robustnessRegularizer (r := r)) S‖ ≤ 2 * ‖S‖ := by
  rw [gradient_robustnessRegularizer_eq hr hR]
  exact norm_gradRegularizer_le S

end GradientProperties

end Papers.arxiv_2505_08022

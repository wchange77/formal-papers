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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_08022.Gradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient Flow Long-Time Stability Estimate

This module formalizes Proposition 3 (`\label{prop:stability_estimate}`,
`\label{eqn:stability_estimate}`) and the associated differential inequality proof
(`\label{eqn:stability_estimate:1}`–`\label{eqn:stability_estimate:5}`,
`output.tex:330-338,1011-1049`) from Section 4 and Appendix C of Schotthöfer, Yang, and Schnake
(`arXiv:2505.08022v1`).

Given a target matrix $M \in \mathbb{R}^{r \times r}$ (`W` in the proof) and regularization weight
$\beta \ge 0$, any differentiable matrix trajectory $S : \mathbb{R} \to \mathbb{R}^{r \times r}$
solving the gradient flow of $\mathcal{J}(S) = \beta \mathcal{R}(S) + \frac{1}{2}\|S - M\|_F^2$,
$$\dot{S}(\tau) = -\nabla \mathcal{J}(S(\tau)) = -(\beta \nabla \mathcal{R}(S(\tau)) + S(\tau) - M)
  \qquad (\tau \in [0, t]),$$
satisfies the differential inequality (`\label{eqn:stability_estimate:5}`)
$$\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}\tau}\|S(\tau) - M\|_F^2 + 2\beta \mathcal{R}(S(\tau))
  + \frac{1}{2}\|S(\tau) - M\|_F^2 \le 2\beta(1 + 2\beta)\|M\|_F^2,$$
and hence for every $t \ge 0$ (`\label{eqn:stability_estimate}`)
$$\frac{1}{2}\|S(t) - M\|_F^2 + 2\beta \int_0^t e^{\tau - t}\mathcal{R}(S(\tau))\,\mathrm{d}\tau
  \le \frac{1}{2} e^{-t}\|S(0) - M\|_F^2 + 2(1 - e^{-t})\beta(1 + 2\beta)\|M\|_F^2.$$

Note: `output.tex:1046` prints `$=$` instead of `$\le$` in the final step after applying Grönwall's
inequality; we formalize the true inequality of Proposition 3 (`\label{eqn:stability_estimate}`) and
record the typo in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2505.08022».objectiveJ`: regularized least-squares objective
  $\mathcal{J}(S) = \beta\,\mathcal{R}(S) + \frac{1}{2}\|S - M\|_F^2$.
- `Papers.«arxiv-2505.08022».hasGradientAt_objectiveJ`,
  `Papers.«arxiv-2505.08022».gradient_objectiveJ_eq`: Frobenius gradient
  $\nabla \mathcal{J}(S) = \beta\,\nabla\mathcal{R}(S) + (S - M)$ at points with
  $\mathcal{R}(S) \neq 0$.
- `Papers.«arxiv-2505.08022».beta_inner_gradRegularizer_le`: Young/Cauchy–Schwarz upper bound
  $\beta \langle \nabla\mathcal{R}(S), M\rangle_F \le \frac{1}{2}\|S - M\|_F^2
   + 2\beta(1 + 2\beta)\|M\|_F^2$.
- `Papers.«arxiv-2505.08022».deriv_half_norm_sq_sub_eq`: exact identity
  $\frac{\mathrm{d}}{\mathrm{d}\tau}(\frac{1}{2}\|S(\tau) - M\|_F^2) =
   \langle \dot{S}(\tau), S(\tau) - M\rangle_F$ via coordinatewise differentiation.
- `Papers.«arxiv-2505.08022».differential_inequality_stability`:
  pointwise differential inequality along the regularized gradient flow.
- `Papers.«arxiv-2505.08022».continuous_robustnessRegularizer`: continuity of
  `robustnessRegularizer`.
- `Papers.«arxiv-2505.08022».stability_estimate`,
  `Papers.«arxiv-2505.08022».stability_estimate_gradient_flow`: long-time Grönwall stability
  estimates.

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 4, Objective $\mathcal{J}$ (line 331): `objectiveJ`, `hasGradientAt_objectiveJ`,
    `gradient_objectiveJ_eq`.
  - Section 4, Proposition 3 / Equation (5) (`\label{prop:stability_estimate}`, lines 332–337) and
    Appendix C (`\label{eqn:stability_estimate:1}`–`\label{eqn:stability_estimate:5}`,
    lines 1011–1049): `beta_inner_gradRegularizer_le`, `deriv_half_norm_sq_sub_eq`,
    `differential_inequality_stability`, `stability_estimate`,
    `stability_estimate_gradient_flow`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Set MeasureTheory

section ObjectiveAndAlgebraicBound

/-- Regularized least-squares objective `J(S) = β * R(S) + (1 / 2) * ‖S - M‖ ^ 2`. -/
noncomputable def objectiveJ {r : ℕ} (β : ℝ) (M S : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  β * robustnessRegularizer S + (1 / 2 : ℝ) * ‖S - M‖ ^ 2

theorem objectiveJ_def {r : ℕ} (β : ℝ) (M S : Matrix (Fin r) (Fin r) ℝ) :
    objectiveJ β M S = β * robustnessRegularizer S + (1 / 2 : ℝ) * ‖S - M‖ ^ 2 := by rfl

/-- Nonnegativity of `objectiveJ β M S` for `0 ≤ β`. -/
theorem objectiveJ_nonneg {r : ℕ} {β : ℝ} (hβ : 0 ≤ β) (M S : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ objectiveJ β M S := by
  rw [objectiveJ_def]
  exact add_nonneg (mul_nonneg hβ (robustnessRegularizer_nonneg S)) (by positivity)

private lemma hasGradientAt_half_norm_sub_sq {r : ℕ} (M S : Matrix (Fin r) (Fin r) ℝ) :
    HasGradientAt (fun X : Matrix (Fin r) (Fin r) ℝ ↦ (1 / 2 : ℝ) * ‖X - M‖ ^ 2) (S - M) S := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ Z : Matrix (Fin r) (Fin r) ℝ,
      (1 / 2 : ℝ) * ‖(S + Z) - M‖ ^ 2 - (1 / 2 : ℝ) * ‖S - M‖ ^ 2 - ⟪S - M, Z⟫_ℝ =
        (1 / 2 : ℝ) * ‖Z‖ ^ 2 := fun Z ↦ by
    have hadd : (S + Z) - M = (S - M) + Z := by abel
    have hsq : ‖(S - M) + Z‖ ^ 2 = ‖S - M‖ ^ 2 + 2 * ⟪S - M, Z⟫_ℝ + ‖Z‖ ^ 2 := by
      simpa only [real_inner_comm] using @norm_add_sq_real _
        Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace (S - M) Z
    rw [hadd, hsq]
    ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hδ : 0 < 2 * ε := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin r) (Fin r) ℝ) hδ] with Z hZ
  rw [mem_ball_zero_iff] at hZ
  rw [hrem Z, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg Z]

/-- Frobenius gradient of `objectiveJ β M`: whenever `0 < r` and `robustnessRegularizer S ≠ 0`,
`HasGradientAt (objectiveJ β M) (β • gradRegularizer S + (S - M)) S`. -/
theorem hasGradientAt_objectiveJ {r : ℕ} (hr : 0 < r) (β : ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) {S : Matrix (Fin r) (Fin r) ℝ}
    (hR : robustnessRegularizer S ≠ 0) :
    HasGradientAt (objectiveJ β M) (β • gradRegularizer S + (S - M)) S := by
  have h1 := hasGradientAt_iff_isLittleO_nhds_zero.mp (hasGradientAt_robustnessRegularizer hr hR)
  have h2 := hasGradientAt_iff_isLittleO_nhds_zero.mp (hasGradientAt_half_norm_sub_sq M S)
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  refine ((h1.const_mul_left β).add h2).congr' (Filter.Eventually.of_forall fun Z ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [objectiveJ_def, objectiveJ_def, inner_add_left,
    Matrix.frobenius_inner_smul_left β (gradRegularizer S) Z, RCLike.conj_to_real]
  ring

/-- `gradient` formula for `objectiveJ β M` on the smooth locus `robustnessRegularizer S ≠ 0`. -/
theorem gradient_objectiveJ_eq {r : ℕ} (hr : 0 < r) (β : ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) {S : Matrix (Fin r) (Fin r) ℝ}
    (hR : robustnessRegularizer S ≠ 0) :
    gradient (objectiveJ β M) S = β • gradRegularizer S + (S - M) :=
  (hasGradientAt_objectiveJ hr β M hR).gradient

/-- Cauchy–Schwarz and Young inequality bound on `β * ⟪gradRegularizer S, M⟫_ℝ`:
for `β ≥ 0` and any `S, M : Matrix (Fin r) (Fin r) ℝ`,
`β * ⟪gradRegularizer S, M⟫_ℝ ≤ (1 / 2) * ‖S - M‖ ^ 2 + 2 * β * (1 + 2 * β) * ‖M‖ ^ 2`. -/
theorem beta_inner_gradRegularizer_le {r : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (S M : Matrix (Fin r) (Fin r) ℝ) :
    β * ⟪gradRegularizer S, M⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖S - M‖ ^ 2 + 2 * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  have hcs : |⟪gradRegularizer S, M⟫_ℝ| ≤ ‖gradRegularizer S‖ * ‖M‖ :=
    abs_real_inner_le_norm (gradRegularizer S) M
  have h1 : ⟪gradRegularizer S, M⟫_ℝ ≤ 2 * ‖S‖ * ‖M‖ := by
    calc
      ⟪gradRegularizer S, M⟫_ℝ ≤ |⟪gradRegularizer S, M⟫_ℝ| := le_abs_self _
      _ ≤ ‖gradRegularizer S‖ * ‖M‖ := hcs
      _ ≤ (2 * ‖S‖) * ‖M‖ :=
          mul_le_mul_of_nonneg_right (norm_gradRegularizer_le S) (norm_nonneg M)
      _ = 2 * ‖S‖ * ‖M‖ := by ring
  have htri : ‖S‖ ≤ ‖S - M‖ + ‖M‖ := by
    calc
      ‖S‖ = ‖(S - M) + M‖ := by simp
      _ ≤ ‖S - M‖ + ‖M‖ := norm_add_le _ _
  have h2 : β * ⟪gradRegularizer S, M⟫_ℝ ≤ 2 * β * (‖S - M‖ * ‖M‖ + ‖M‖ ^ 2) := by
    calc
      β * ⟪gradRegularizer S, M⟫_ℝ ≤ β * (2 * ‖S‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left h1 hβ
      _ ≤ β * (2 * (‖S - M‖ + ‖M‖) * ‖M‖) := by gcongr
      _ = 2 * β * (‖S - M‖ * ‖M‖ + ‖M‖ ^ 2) := by ring
  have h2b : 2 * β * (‖S - M‖ * ‖M‖) ≤ (1 / 2 : ℝ) * ‖S - M‖ ^ 2 + 2 * β ^ 2 * ‖M‖ ^ 2 := by
    have hexp : 0 ≤ (1 / 2 : ℝ) * (‖S - M‖ - 2 * β * ‖M‖) ^ 2 := by positivity
    linarith [hexp]
  have h3 : 2 * β * (‖S - M‖ * ‖M‖ + ‖M‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖S - M‖ ^ 2 + 2 * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
    nlinarith [h2b]
  exact h2.trans h3

end ObjectiveAndAlgebraicBound

section CoordinateDerivHelpers

/-- Coordinate projection `A ↦ A i j` as a continuous linear functional under the Frobenius norm. -/
private noncomputable def coordCLM {r : ℕ} (i j : Fin r) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ :=
  let φ : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  φ.toContinuousLinearMap

private lemma continuous_coord {r : ℕ} (i j : Fin r) :
    Continuous (fun A : Matrix (Fin r) (Fin r) ℝ ↦ A i j) :=
  (coordCLM i j).continuous

private lemma hasDerivAt_matrix_apply {r : ℕ} {S S' : ℝ → Matrix (Fin r) (Fin r) ℝ} {t : ℝ}
    (hderiv : HasDerivAt S (S' t) t) (i j : Fin r) :
    HasDerivAt (fun τ ↦ S τ i j) (S' t i j) t :=
  ((coordCLM i j).hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv rfl

/-- Squared Frobenius norm matches the sum of squared entries `∑ i, ∑ j, (A i j) ^ 2`. -/
private lemma frobenius_norm_sq_eq_sum_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Coordinatewise product rule for the half squared Frobenius distance**:
if `HasDerivAt S (S' τ) τ`, then
`HasDerivAt (fun s ↦ (1 / 2) * ‖S s - M‖ ^ 2) ⟪S' τ, S τ - M⟫_ℝ τ`. -/
theorem deriv_half_norm_sq_sub_eq {r : ℕ} {S S' : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (M : Matrix (Fin r) (Fin r) ℝ) {τ : ℝ} (hderiv : HasDerivAt S (S' τ) τ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖S s - M‖ ^ 2) ⟪S' τ, S τ - M⟫_ℝ τ := by
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖S s - M‖ ^ 2) =
      fun s ↦ ∑ i : Fin r, ∑ j : Fin r, (1 / 2 : ℝ) * (S s i j - M i j) ^ 2 := by
    ext s
    rw [frobenius_norm_sq_eq_sum_sum_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    rfl
  rw [hfun, Matrix.frobenius_real_inner_eq_sum_mul]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hij : HasDerivAt (fun s ↦ S s i j - M i j) (S' τ i j) τ :=
    (hasDerivAt_matrix_apply hderiv i j).sub_const (M i j)
  have hpow : HasDerivAt (fun s ↦ (S s i j - M i j) ^ 2) (2 * (S τ i j - M i j) * S' τ i j) τ := by
    convert HasDerivAt.pow hij 2 using 1
    ring
  have hmul : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (S s i j - M i j) ^ 2)
      ((1 / 2 : ℝ) * (2 * (S τ i j - M i j) * S' τ i j)) τ :=
    hpow.const_mul (1 / 2 : ℝ)
  refine hmul.congr_deriv ?_
  simp only [Matrix.sub_apply]
  ring

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} {f : ι → X → ℝ} (hf : ∀ i : ι, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) S := by
  classical
  have h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- Continuity of `robustnessRegularizer` in the Frobenius norm topology. -/
theorem continuous_robustnessRegularizer {r : ℕ} :
    Continuous (robustnessRegularizer (r := r)) := by
  have hcont_entry : ∀ i j : Fin r,
      Continuous (fun S : Matrix (Fin r) (Fin r) ℝ ↦ residualMatrix S i j) := fun i j ↦ by
    have hsub : (fun S : Matrix (Fin r) (Fin r) ℝ ↦ residualMatrix S i j) =
        fun S ↦ (∑ k : Fin r, S k i * S k j) -
          (1 / (r : ℝ)) * (∑ a : Fin r, ∑ b : Fin r, S a b ^ 2) *
            (if i = j then (1 : ℝ) else 0) := by
      ext S
      simp only [residualMatrix_def, alphaSq_def, frobenius_norm_sq_eq_sum_sum_sq,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply]
    rw [hsub]
    refine Continuous.sub ?_ ?_
    · exact continuous_sum_univ fun k ↦ (continuous_coord k i).mul (continuous_coord k j)
    · exact Continuous.mul
        (continuous_const.mul (continuous_sum_univ fun a ↦
          continuous_sum_univ fun b ↦ (continuous_coord a b).pow 2))
        continuous_const
  have hcont_sq : Continuous (fun S : Matrix (Fin r) (Fin r) ℝ ↦
      ∑ i : Fin r, ∑ j : Fin r, residualMatrix S i j ^ 2) :=
    continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦ (hcont_entry i j).pow 2
  have hfun : (robustnessRegularizer (r := r)) =
      fun S ↦ Real.sqrt (∑ i : Fin r, ∑ j : Fin r, residualMatrix S i j ^ 2) := by
    ext S
    rw [robustnessRegularizer_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hfun]
  exact hcont_sq.sqrt

end CoordinateDerivHelpers

section StabilityEstimate

open scoped Topology

/-- **Pointwise differential inequality along the regularized gradient flow**:
if `S` solves `S' τ + β • gradRegularizer (S τ) + S τ = M` at `τ`, with `0 < r` and `0 ≤ β`,
then
`deriv (fun s ↦ (1 / 2) * ‖S s - M‖ ^ 2) τ + 2 * β * robustnessRegularizer (S τ) +
  (1 / 2) * ‖S τ - M‖ ^ 2 ≤ 2 * β * (1 + 2 * β) * ‖M‖ ^ 2`. -/
theorem differential_inequality_stability {r : ℕ} (hr : 0 < r) {β : ℝ} (hβ : 0 ≤ β)
    (M : Matrix (Fin r) (Fin r) ℝ)
    {S S' : ℝ → Matrix (Fin r) (Fin r) ℝ} {τ : ℝ}
    (hderiv : HasDerivAt S (S' τ) τ)
    (hode : S' τ + β • gradRegularizer (S τ) + S τ = M) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖S s - M‖ ^ 2) ⟪S' τ, S τ - M⟫_ℝ τ ∧
      ⟪S' τ, S τ - M⟫_ℝ + 2 * β * robustnessRegularizer (S τ) +
        (1 / 2 : ℝ) * ‖S τ - M‖ ^ 2 ≤ 2 * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  have hhd := deriv_half_norm_sq_sub_eq M hderiv
  have hS'_eq : S' τ = -(β • gradRegularizer (S τ)) - (S τ - M) := by
    have h1 := eq_sub_of_add_eq hode
    ext i j
    have hij := congr_fun (congr_fun h1 i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul] at hij ⊢
    linarith
  have hinner_eq : ⟪S' τ, S τ - M⟫_ℝ + β * ⟪gradRegularizer (S τ), S τ⟫_ℝ + ‖S τ - M‖ ^ 2 =
      β * ⟪gradRegularizer (S τ), M⟫_ℝ := by
    rw [hS'_eq, inner_sub_left, inner_neg_left,
      Matrix.frobenius_inner_smul_left β (gradRegularizer (S τ)) (S τ - M),
      inner_sub_right (gradRegularizer (S τ)) (S τ) M,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have heuler :
      β * ⟪gradRegularizer (S τ), S τ⟫_ℝ = 2 * β * robustnessRegularizer (S τ) := by
    rw [inner_gradRegularizer_self hr (S τ)]
    ring
  have hyoung := beta_inner_gradRegularizer_le hβ (S τ) M
  refine ⟨hhd, ?_⟩
  linarith [hinner_eq, heuler, hyoung]

/-- **Long-time Grönwall stability estimate**: for `0 < r`, `0 ≤ β`, any constant matrix
`M : Matrix (Fin r) (Fin r) ℝ`, any `t ≥ 0`, and any trajectory
`S : ℝ → Matrix (Fin r) (Fin r) ℝ` differentiable on `[0, t]` with derivative `S'` satisfying
`S' τ + β • gradRegularizer (S τ) + S τ = M` for all `τ ∈ [0, t]`,
`(1 / 2) * ‖S t - M‖ ^ 2 + 2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * R(S τ) ≤
  (1 / 2) * Real.exp (-t) * ‖S 0 - M‖ ^ 2 +
    2 * (1 - Real.exp (-t)) * β * (1 + 2 * β) * ‖M‖ ^ 2`. -/
theorem stability_estimate {r : ℕ} (hr : 0 < r) {β : ℝ} (hβ : 0 ≤ β)
    (M : Matrix (Fin r) (Fin r) ℝ)
    {S S' : ℝ → Matrix (Fin r) (Fin r) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt S (S' τ) τ)
    (hode : ∀ τ ∈ Icc 0 t, S' τ + β • gradRegularizer (S τ) + S τ = M) :
    (1 / 2 : ℝ) * ‖S t - M‖ ^ 2 +
        2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * robustnessRegularizer (S τ) ≤
      (1 / 2 : ℝ) * Real.exp (-t) * ‖S 0 - M‖ ^ 2 +
        2 * (1 - Real.exp (-t)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  let E : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ‖S τ - M‖ ^ 2
  let C : ℝ := 2 * β * (1 + 2 * β) * ‖M‖ ^ 2
  have hS_cont : ContinuousOn S (Icc 0 t) :=
    fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt
  have hR_cont : ContinuousOn (fun τ ↦ robustnessRegularizer (S τ)) (Icc 0 t) :=
    continuous_robustnessRegularizer.continuousOn.comp hS_cont (Set.mapsTo_image _ _)
  have hg_cont : ContinuousOn (fun τ ↦ Real.exp τ * (2 * β * robustnessRegularizer (S τ)))
      (Icc 0 t) :=
    (Real.continuous_exp.continuousOn).mul (continuousOn_const.mul hR_cont)
  have hg_int : IntervalIntegrable
      (fun τ ↦ Real.exp τ * (2 * β * robustnessRegularizer (S τ))) volume 0 t :=
    hg_cont.intervalIntegrable_of_Icc ht
  let G : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, Real.exp τ * (2 * β * robustnessRegularizer (S τ))
  let φ : ℝ → ℝ := fun u ↦ Real.exp u * E u + G u - C * Real.exp u
  have hdiff_pt : ∀ τ ∈ Ioo 0 t,
      HasDerivAt φ
        (Real.exp τ * (E τ + ⟪S' τ, S τ - M⟫_ℝ + 2 * β * robustnessRegularizer (S τ) - C)) τ :=
    fun τ hτ ↦ by
      have hτ_icc : τ ∈ Icc 0 t := Ioo_subset_Icc_self hτ
      have hdi := differential_inequality_stability hr hβ M (hderiv τ hτ_icc) (hode τ hτ_icc)
      have hE_deriv : HasDerivAt E ⟪S' τ, S τ - M⟫_ℝ τ := hdi.1
      have hexp_deriv : HasDerivAt Real.exp (Real.exp τ) τ := Real.hasDerivAt_exp τ
      have hprod_deriv : HasDerivAt (fun u ↦ Real.exp u * E u)
          (Real.exp τ * E τ + Real.exp τ * ⟪S' τ, S τ - M⟫_ℝ) τ :=
        (hexp_deriv.mul hE_deriv).congr_deriv (by ring)
      have hG_deriv : HasDerivAt G
          (Real.exp τ * (2 * β * robustnessRegularizer (S τ))) τ := by
        have hint : IntervalIntegrable
            (fun s ↦ Real.exp s * (2 * β * robustnessRegularizer (S s))) volume 0 τ :=
          hg_int.mono_set (by
            rw [Set.uIcc_of_le ht, Set.uIcc_of_le hτ.1.le]
            exact Set.Icc_subset_Icc_right hτ.2.le)
        have hstrong : ContinuousAt
            (fun s ↦ Real.exp s * (2 * β * robustnessRegularizer (S s))) τ :=
          hg_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
        have hmeas : StronglyMeasurableAtFilter
            (fun s ↦ Real.exp s * (2 * β * robustnessRegularizer (S s))) (𝓝 τ) volume :=
          (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ
        exact intervalIntegral.integral_hasDerivAt_right hint hmeas hstrong
      have hC_deriv : HasDerivAt (fun u ↦ C * Real.exp u) (C * Real.exp τ) τ :=
        (Real.hasDerivAt_exp τ).const_mul C
      exact ((hprod_deriv.add hG_deriv).sub hC_deriv).congr_deriv (by ring)
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    have hE_cont : ContinuousOn E (Icc 0 t) := by
      have hsum : E =
          fun s ↦ ∑ i : Fin r, ∑ j : Fin r, (1 / 2 : ℝ) * (S s i j - M i j) ^ 2 := by
        ext s
        simp only [E, frobenius_norm_sq_eq_sum_sum_sq, Finset.mul_sum]
        rfl
      rw [hsum]
      exact continuousOn_sum_univ fun i ↦ continuousOn_sum_univ fun j ↦
        continuousOn_const.mul
          ((((continuous_coord i j).continuousOn.comp hS_cont (Set.mapsTo_image _ _)).sub
            continuousOn_const).pow 2)
    have hG_cont : ContinuousOn G (Icc 0 t) := by
      have hcont_all := intervalIntegral.continuousOn_primitive_interval' hg_int
        (by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩)
      rwa [Set.uIcc_of_le ht] at hcont_all
    exact (((Real.continuous_exp.continuousOn).mul hE_cont).add hG_cont).sub
      (continuousOn_const.mul Real.continuous_exp.continuousOn)
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 t)) := by
    rw [interior_Icc]
    intro τ hτ
    exact (hdiff_pt τ hτ).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ τ ∈ interior (Icc 0 t), deriv φ τ ≤ 0 := by
    rw [interior_Icc]
    intro τ hτ
    rw [(hdiff_pt τ hτ).deriv]
    have hdi := (differential_inequality_stability hr hβ M
      (hderiv τ (Ioo_subset_Icc_self hτ)) (hode τ (Ioo_subset_Icc_self hτ))).2
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos τ).le (by dsimp [E, C]; linarith)
  have hφ_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont hφ_diff hφ_nonpos
  have hcmp : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hG0 : G 0 = 0 := by dsimp [G]; exact intervalIntegral.integral_same
  have hexp0 : Real.exp 0 = 1 := Real.exp_zero
  have hGt_eq : Real.exp (-t) * G t =
      2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * robustnessRegularizer (S τ) := by
    have hmul_int : Real.exp (-t) * G t =
        ∫ τ in (0 : ℝ)..t, Real.exp (-t) * (Real.exp τ * (2 * β * robustnessRegularizer (S τ))) :=
      (intervalIntegral.integral_const_mul (Real.exp (-t))
        (fun τ ↦ Real.exp τ * (2 * β * robustnessRegularizer (S τ)))).symm
    rw [hmul_int]
    have hint_eq :
        ∫ τ in (0 : ℝ)..t, Real.exp (-t) * (Real.exp τ * (2 * β * robustnessRegularizer (S τ))) =
          ∫ τ in (0 : ℝ)..t, 2 * β * (Real.exp (τ - t) * robustnessRegularizer (S τ)) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [← mul_assoc (Real.exp (-t)) (Real.exp τ), ← Real.exp_add]
      have harg : -t + τ = τ - t := by ring
      rw [harg]
      ring
    rw [hint_eq, intervalIntegral.integral_const_mul (2 * β)]
  have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_sub : Real.exp (-t) * (C * Real.exp t - C) = (1 - Real.exp (-t)) * C := by
    calc
      Real.exp (-t) * (C * Real.exp t - C)
        = (Real.exp (-t) * Real.exp t) * C - Real.exp (-t) * C := by ring
      _ = 1 * C - Real.exp (-t) * C := by rw [hexp_cancel]
      _ = (1 - Real.exp (-t)) * C := by ring
  have hlhs_id : Real.exp (-t) * (Real.exp t * E t + G t) = E t + Real.exp (-t) * G t := by
    calc
      Real.exp (-t) * (Real.exp t * E t + G t)
        = (Real.exp (-t) * Real.exp t) * E t + Real.exp (-t) * G t := by ring
      _ = E t + Real.exp (-t) * G t := by rw [hexp_cancel, one_mul]
  have hcmp_expanded : Real.exp t * E t + G t ≤ E 0 + (C * Real.exp t - C) := by
    dsimp [φ] at hcmp
    rw [hG0, hexp0, one_mul, mul_one, add_zero] at hcmp
    linarith
  have hscaled : Real.exp (-t) * (Real.exp t * E t + G t) ≤
      Real.exp (-t) * (E 0 + (C * Real.exp t - C)) :=
    mul_le_mul_of_nonneg_left hcmp_expanded (Real.exp_pos (-t)).le
  rw [hlhs_id, hGt_eq, mul_add, hexp_sub] at hscaled
  calc
    (1 / 2 : ℝ) * ‖S t - M‖ ^ 2 +
        2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * robustnessRegularizer (S τ)
      = E t + 2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * robustnessRegularizer (S τ) := rfl
    _ ≤ Real.exp (-t) * E 0 + (1 - Real.exp (-t)) * C := hscaled
    _ = (1 / 2 : ℝ) * Real.exp (-t) * ‖S 0 - M‖ ^ 2 +
          2 * (1 - Real.exp (-t)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
        dsimp [E, C]; ring

/-- **Gradient-flow form of the long-time stability estimate**: along any smooth trajectory
`S : ℝ → Matrix (Fin r) (Fin r) ℝ` on `[0, t]` staying in the smooth locus
`robustnessRegularizer (S τ) ≠ 0` and solving the gradient flow
`S' τ = -gradient (objectiveJ β M) (S τ)` of `objectiveJ β M`, the Grönwall stability bound
holds. -/
theorem stability_estimate_gradient_flow {r : ℕ} (hr : 0 < r) {β : ℝ} (hβ : 0 ≤ β)
    (M : Matrix (Fin r) (Fin r) ℝ)
    {S S' : ℝ → Matrix (Fin r) (Fin r) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt S (S' τ) τ)
    (hR : ∀ τ ∈ Icc 0 t, robustnessRegularizer (S τ) ≠ 0)
    (hflow : ∀ τ ∈ Icc 0 t, S' τ = -gradient (objectiveJ β M) (S τ)) :
    (1 / 2 : ℝ) * ‖S t - M‖ ^ 2 +
        2 * β * ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) * robustnessRegularizer (S τ) ≤
      (1 / 2 : ℝ) * Real.exp (-t) * ‖S 0 - M‖ ^ 2 +
        2 * (1 - Real.exp (-t)) * β * (1 + 2 * β) * ‖M‖ ^ 2 := by
  refine stability_estimate hr hβ M ht hderiv fun τ hτ ↦ ?_
  rw [hflow τ hτ, gradient_objectiveJ_eq hr β M (hR τ hτ)]
  abel

end StabilityEstimate

end Papers.arxiv_2505_08022

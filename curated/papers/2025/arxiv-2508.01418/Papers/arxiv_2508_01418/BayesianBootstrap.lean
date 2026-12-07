module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Gibson, "Bayesian Conformal
   Prediction via the Bayesian Bootstrap", arXiv:2508.01418 (v1),
   https://arxiv.org/abs/2508.01418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Dirichlet.Concentration
public import TauCeti.Probability.Distributions.Dirichlet.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Bayesian Bootstrap Predictive Inference and Symmetric Dirichlet Concentration

This module formalizes Section 2.1 and the Dirichlet concentration properties of Section 2.3 of
Graham Gibson, *Bayesian Conformal Prediction via the Bayesian Bootstrap* (`arXiv:2508.01418v1`):

1. **Symmetric Dirichlet Reweighting Law (`Section 2.1` & `Section 2.3`)**:
   the symmetric Dirichlet distribution $w = (w_1, \dots, w_n) \sim \mathrm{Dirichlet}(\alpha,
   \dots, \alpha)$ on `EuclideanSpace ℝ ι` built on `TauCeti.Probability.dirichletMeasure`, the
   uniform weight vector $u_\iota = (|\iota|^{-1}, \dots, |\iota|^{-1})$, exact coordinate means,
   variances, covariances, expected squared Euclidean distance
   $\mathbb{E}[\|w - u_\iota\|^2] = \frac{|\iota| - 1}{|\iota|(|\iota|\alpha + 1)}$ strictly
   decreasing with $\alpha > 0$, weak continuity in $\alpha \in (0, \infty)$, and weak concentration
   limits as $\alpha \to 0^+$ (uniform over simplex vertices) and $\alpha \to +\infty$ (point mass
   at $u_\iota$).
2. **Bayesian Bootstrap Predictive Distribution (`Section 2.1`, line 46)**:
   $p_{\mathrm{BB},\alpha}(y^* \mid x^*, \mathcal{D}_n) =
   \mathbb{E}_w[p(y^* \mid x^*, \mathcal{D}_n, w)]$, its nonnegativity, strict positivity, bounds,
   evaluation on affine-in-$w$ predictive models, Fubini normalization, continuity in $\alpha > 0$,
   and endpoint limits as $\alpha \to 0^+$ and $\alpha \to +\infty$.

## Main declarations

- `Papers.arxiv_2508_01418.symmetricDirichletMeasure`,
  `Papers.arxiv_2508_01418.symmetricDirichletProbMeasure`,
  `Papers.arxiv_2508_01418.uniformWeightVector`,
  `Papers.arxiv_2508_01418.uniformWeightSimplex`:
  symmetric $\mathrm{Dirichlet}(\alpha, \dots, \alpha)$ measure and uniform simplex weights.
- `Papers.arxiv_2508_01418.integral_eval_symmetricDirichletMeasure`,
  `Papers.arxiv_2508_01418.integral_id_symmetricDirichletMeasure`,
  `Papers.arxiv_2508_01418.variance_eval_symmetricDirichletMeasure`,
  `Papers.arxiv_2508_01418.covariance_eval_symmetricDirichletMeasure_of_ne`,
  `Papers.arxiv_2508_01418.integral_norm_sub_uniformWeightVector_sq_symmetricDirichletMeasure`,
  `Papers.arxiv_2508_01418.integral_norm_sub_uniformWeightVector_sq_strictAnti`,
  `Papers.arxiv_2508_01418.continuous_symmetricDirichletProbMeasure`,
  `Papers.arxiv_2508_01418.tendsto_symmetricDirichletProbMeasure_atTop`,
  `Papers.arxiv_2508_01418.tendsto_symmetricDirichletProbMeasure_atBot`:
  moments, weak continuity, and $\alpha$-concentration of symmetric Dirichlet weights.
- `Papers.arxiv_2508_01418.bayesianBootstrapPredictive`,
  `Papers.arxiv_2508_01418.bayesianBootstrapPredictive_nonneg`,
  `Papers.arxiv_2508_01418.bayesianBootstrapPredictive_pos`,
  `Papers.arxiv_2508_01418.bayesianBootstrapPredictive_const`,
  `Papers.arxiv_2508_01418.bayesianBootstrapPredictive_affine`,
  `Papers.arxiv_2508_01418.integral_bayesianBootstrapPredictive_eq_one`,
  `Papers.arxiv_2508_01418.continuousOn_bayesianBootstrapPredictive`,
  `Papers.arxiv_2508_01418.tendsto_bayesianBootstrapPredictive_atTop`,
  `Papers.arxiv_2508_01418.tendsto_bayesianBootstrapPredictive_atBot`:
  Bayesian bootstrap predictive distribution, normalization, continuity, and limiting behavior.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01418v1`).

- Section 2.1, lines 44–48 (Dirichlet weights $w \sim \mathrm{Dirichlet}(\alpha, \dots, \alpha)$
  and Bayesian bootstrap predictive distribution $p_{\mathrm{BB}}(y^* \mid x^*, \mathcal{D}_n)$):
  `symmetricDirichletMeasure`, `uniformWeightVector`, `bayesianBootstrapPredictive`,
  `bayesianBootstrapPredictive_nonneg`, `bayesianBootstrapPredictive_pos`,
  `bayesianBootstrapPredictive_const`, `bayesianBootstrapPredictive_affine`,
  `integral_bayesianBootstrapPredictive_eq_one`.
- Section 2.3, lines 62–65 (role of the Dirichlet concentration parameter $\alpha$ in controlling
  the spread of the Bayesian bootstrap weights):
  `integral_eval_symmetricDirichletMeasure`, `integral_id_symmetricDirichletMeasure`,
  `variance_eval_symmetricDirichletMeasure`, `covariance_eval_symmetricDirichletMeasure_of_ne`,
  `integral_norm_sub_uniformWeightVector_sq_symmetricDirichletMeasure`,
  `integral_norm_sub_uniformWeightVector_sq_strictAnti`,
  `continuous_symmetricDirichletProbMeasure`, `tendsto_symmetricDirichletProbMeasure_atTop`,
  `tendsto_symmetricDirichletProbMeasure_atBot`,
  `continuousOn_bayesianBootstrapPredictive`, `tendsto_bayesianBootstrapPredictive_atTop`,
  `tendsto_bayesianBootstrapPredictive_atBot`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01418

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 2.1 & Section 2.3: Symmetric Dirichlet Reweighting and Concentration -/

section SymmetricDirichlet

/-- The symmetric Dirichlet distribution $\mathrm{Dirichlet}(\alpha, \dots, \alpha)$ on
`EuclideanSpace ℝ ι` with scalar concentration parameter $\alpha \in \mathbb{R}$, defined via
`TauCeti.Probability.dirichletMeasure`. -/
def symmetricDirichletMeasure (ι : Type*) [Fintype ι] (α : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ α)

/-- Defining formula for `symmetricDirichletMeasure`. -/
theorem symmetricDirichletMeasure_def (ι : Type*) [Fintype ι] (α : ℝ) :
    symmetricDirichletMeasure ι α = TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ α) := by
  rfl

/-- The uniform weight vector $u_\iota = (|\iota|^{-1}, \dots, |\iota|^{-1})$ in
`EuclideanSpace ℝ ι`. -/
def uniformWeightVector (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)

/-- Coordinate evaluation of `uniformWeightVector`. -/
@[simp, grind =]
theorem uniformWeightVector_apply (ι : Type*) [Fintype ι] (i : ι) :
    uniformWeightVector ι i = (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- On a nonempty finite index type $\iota$, the coordinates of `uniformWeightVector ι` sum to
$1$. -/
theorem sum_uniformWeightVector (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∑ i : ι, uniformWeightVector ι i = 1 := by
  simp only [uniformWeightVector_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The Euclidean norm of `uniformWeightVector ι` is at most $1$. -/
theorem norm_uniformWeightVector_le_one (ι : Type*) [Fintype ι] [Nonempty ι] :
    ‖uniformWeightVector ι‖ ≤ 1 := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformWeightVector ι‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformWeightVector_apply, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      hcard_pos.le), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hge : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hmul : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
      field_simp [hcard_pos.ne']
    rw [hmul]
    exact inv_le_one_of_one_le₀ hge
  nlinarith [norm_nonneg (uniformWeightVector ι)]

/-- The uniform probability point on the real standard simplex `Convexity.StdSimplex ℝ ι`. -/
def uniformWeightSimplex (ι : Type*) [Fintype ι] [Nonempty ι] : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
  nonneg := fun _ ↦ by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Every coordinate weight of `uniformWeightSimplex ι` equals $|\iota|^{-1}$. -/
@[simp, grind =]
theorem uniformWeightSimplex_weights (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformWeightSimplex ι).weights i = (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- The uniform probability point on the nonnegative standard simplex
`Convexity.StdSimplex ℝ≥0 ι`. -/
def uniformWeightSimplexNNReal (ι : Type*) [Fintype ι] [Nonempty ι] :
    Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹)
  nonneg := fun _ ↦ by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Every coordinate weight of `uniformWeightSimplexNNReal ι` equals $|\iota|^{-1}$. -/
@[simp, grind =]
theorem uniformWeightSimplexNNReal_weights (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformWeightSimplexNNReal ι).weights i = (Fintype.card ι : ℝ≥0)⁻¹ := by
  rfl

/-- The symmetric Dirichlet law bundled as a `ProbabilityMeasure (EuclideanSpace ℝ ι)` for
$\alpha \in (0, \infty)$. -/
def symmetricDirichletProbMeasure (ι : Type*) [Fintype ι] [Nonempty ι] (α : Ioi (0 : ℝ)) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨symmetricDirichletMeasure ι (α : ℝ),
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ α.2)⟩

/-- Underlying measure of `symmetricDirichletProbMeasure`. -/
@[simp, grind =]
theorem coe_symmetricDirichletProbMeasure (ι : Type*) [Fintype ι] [Nonempty ι] (α : Ioi (0 : ℝ)) :
    (symmetricDirichletProbMeasure ι α : Measure (EuclideanSpace ℝ ι)) =
      symmetricDirichletMeasure ι (α : ℝ) := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- For a nonempty index type $\iota$ and positive concentration parameter $\alpha > 0$,
`symmetricDirichletMeasure ι α` is a probability measure. -/
theorem isProbabilityMeasure_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
  TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ hα)

/-- Characterization of when `symmetricDirichletMeasure ι α` is a probability measure. -/
@[simp, grind =]
theorem isProbabilityMeasure_symmetricDirichletMeasure_iff [Nonempty ι] {α : ℝ} :
    IsProbabilityMeasure (symmetricDirichletMeasure ι α) ↔ 0 < α := by
  rw [symmetricDirichletMeasure_def,
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure_iff]
  exact ⟨fun h ↦ h.2 (Classical.arbitrary ι), fun h ↦ ⟨inferInstance, fun _ ↦ h⟩⟩

/-- Under `symmetricDirichletMeasure ι α`, all coordinates $w_i$ are almost everywhere strictly
positive. -/
theorem ae_pos_symmetricDirichletMeasure {α : ℝ} :
    ∀ᵐ w ∂symmetricDirichletMeasure ι α, ∀ i : ι, 0 < w i :=
  TauCeti.Probability.ae_pos_dirichletMeasure

/-- Under `symmetricDirichletMeasure ι α`, the coordinates almost everywhere sum to $1$. -/
theorem ae_sum_eq_one_symmetricDirichletMeasure {α : ℝ} :
    ∀ᵐ w ∂symmetricDirichletMeasure ι α, ∑ i : ι, w i = 1 :=
  TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

/-- Under `symmetricDirichletMeasure ι α`, the Euclidean norm of $w$ is almost everywhere at most
$1$. -/
theorem ae_norm_le_one_symmetricDirichletMeasure {α : ℝ} :
    ∀ᵐ w ∂symmetricDirichletMeasure ι α, ‖w‖ ≤ 1 :=
  TauCeti.Probability.ae_norm_le_one_dirichletMeasure

/-- Every coordinate of `symmetricDirichletMeasure ι α` is integrable. -/
theorem integrable_eval_symmetricDirichletMeasure {α : ℝ} (i : ι) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦ w i) (symmetricDirichletMeasure ι α) := by
  rw [symmetricDirichletMeasure_def]
  exact memLp_one_iff_integrable.mp
    (TauCeti.Probability.memLp_eval_dirichletMeasure (a := fun _ : ι ↦ α) i 1)

/-- Under `symmetricDirichletMeasure ι α` with $\alpha > 0$, every coordinate weight $w_i$ has
expectation $|\iota|^{-1}$. -/
theorem integral_eval_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α) (i : ι) :
    ∫ w, w i ∂symmetricDirichletMeasure ι α = (Fintype.card ι : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα_ne : α ≠ 0 := hα.ne'
  rw [symmetricDirichletMeasure_def,
    TauCeti.Probability.integral_eval_dirichletMeasure (fun _ ↦ hα) i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard, hα_ne]

/-- Under `symmetricDirichletMeasure ι α` with $\alpha > 0$, each centered coordinate perturbation
$w_i - |\iota|^{-1}$ has zero expectation. -/
theorem integral_sub_inv_card_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (i : ι) :
    ∫ w, (w i - (Fintype.card ι : ℝ)⁻¹) ∂symmetricDirichletMeasure ι α = 0 := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  rw [integral_sub (integrable_eval_symmetricDirichletMeasure i) (integrable_const _),
    integral_eval_symmetricDirichletMeasure hα i, integral_const, probReal_univ, one_smul,
    sub_self]

/-- The Bochner mean of `symmetricDirichletMeasure ι α` for $\alpha > 0$ is
`uniformWeightVector ι`. -/
@[simp, grind =]
theorem integral_id_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    ∫ w, w ∂symmetricDirichletMeasure ι α = uniformWeightVector ι := by
  refine (EuclideanSpace.equiv ι ℝ).injective ?_
  ext i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (TauCeti.Probability.integrable_id_dirichletMeasure (a := fun _ : ι ↦ α))
  simp only [EuclideanSpace.coe_proj, id_eq] at h
  change (∫ w, w ∂TauCeti.Probability.dirichletMeasure (fun _ : ι ↦ α)) i =
    (Fintype.card ι : ℝ)⁻¹
  rw [← h, ← symmetricDirichletMeasure_def, integral_eval_symmetricDirichletMeasure hα i]

/-- Under `symmetricDirichletMeasure ι α` with $\alpha > 0$, the variance of each coordinate $w_i$
equals $\frac{|\iota| - 1}{|\iota|^2 (|\iota| \alpha + 1)}$. -/
theorem variance_eval_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α) (i : ι) :
    Var[fun w ↦ w i; symmetricDirichletMeasure ι α] =
      ((Fintype.card ι : ℝ) - 1) /
        ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * α + 1)) := by
  rw [symmetricDirichletMeasure_def,
    TauCeti.Probability.variance_eval_dirichletMeasure (fun _ ↦ hα) i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hα_ne : α ≠ 0 := hα.ne'
  have h1 : α * ((Fintype.card ι : ℝ) * α - α) =
      α ^ 2 * ((Fintype.card ι : ℝ) - 1) := by ring
  have h2 : ((Fintype.card ι : ℝ) * α) ^ 2 * ((Fintype.card ι : ℝ) * α + 1) =
      α ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * α + 1)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hα_ne)]

/-- Under `symmetricDirichletMeasure ι α` with $\alpha > 0$, the covariance of two distinct
coordinates $w_i$ and $w_j$ ($i \ne j$) equals $-\frac{1}{|\iota|^2 (|\iota| \alpha + 1)}$. -/
theorem covariance_eval_symmetricDirichletMeasure_of_ne [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {i j : ι} (hij : i ≠ j) :
    cov[fun w ↦ w i, fun w ↦ w j; symmetricDirichletMeasure ι α] =
      -1 / ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * α + 1)) := by
  rw [symmetricDirichletMeasure_def,
    TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne (fun _ ↦ hα) hij]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hα_ne : α ≠ 0 := hα.ne'
  have h1 : -(α * α) = α ^ 2 * (-1) := by ring
  have h2 : ((Fintype.card ι : ℝ) * α) ^ 2 * ((Fintype.card ι : ℝ) * α + 1) =
      α ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * α + 1)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hα_ne)]

/-- The expected squared Euclidean distance from `uniformWeightVector ι` under
`symmetricDirichletMeasure ι α` ($\alpha > 0$) equals
$\frac{|\iota| - 1}{|\iota| (|\iota| \alpha + 1)}$. -/
theorem integral_norm_sub_uniformWeightVector_sq_symmetricDirichletMeasure [Nonempty ι]
    {α : ℝ} (hα : 0 < α) :
    ∫ w, ‖w - uniformWeightVector ι‖ ^ 2 ∂symmetricDirichletMeasure ι α =
      ((Fintype.card ι : ℝ) - 1) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * α + 1)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
  have hc : 0 < (Fintype.card ι : ℝ) * α := mul_pos hcard_pos hα
  have hp : ∀ i : ι, 0 < (uniformWeightSimplex ι).weights i := fun _ ↦ by
    rw [uniformWeightSimplex_weights]
    exact inv_pos.mpr hcard_pos
  have hparam : (fun _ : ι ↦ α) =
      fun i : ι ↦ ((Fintype.card ι : ℝ) * α) * (uniformWeightSimplex ι).weights i := by
    ext i
    rw [uniformWeightSimplex_weights]
    field_simp [hcard_ne]
  have hmain := TauCeti.Probability.integral_norm_sub_sq_dirichletMeasure_smul
    (uniformWeightSimplex ι) hp hc
  rw [← hparam] at hmain
  have hvec : (EuclideanSpace.equiv ι ℝ).symm (uniformWeightSimplex ι).weights =
      uniformWeightVector ι := rfl
  rw [symmetricDirichletMeasure_def, ← hvec, hmain]
  simp only [uniformWeightSimplex_weights, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne]

/-- When $|\iota| \ge 2$ (`[Nontrivial ι]`), increasing the Dirichlet concentration parameter
$\alpha > 0$ strictly reduces the expected squared Euclidean deviation
$\mathbb{E}[\|w - u_\iota\|^2]$ of the Bayesian bootstrap weights from uniform weights. -/
theorem integral_norm_sub_uniformWeightVector_sq_strictAnti [Nonempty ι] [Nontrivial ι]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    (∫ w, ‖w - uniformWeightVector ι‖ ^ 2 ∂symmetricDirichletMeasure ι α₂) <
      ∫ w, ‖w - uniformWeightVector ι‖ ^ 2 ∂symmetricDirichletMeasure ι α₁ := by
  have hα₂ : 0 < α₂ := hα₁.trans hα₁₂
  rw [integral_norm_sub_uniformWeightVector_sq_symmetricDirichletMeasure hα₁,
    integral_norm_sub_uniformWeightVector_sq_symmetricDirichletMeasure hα₂]
  have hcard_gt : (1 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.one_lt_card
  have hcard_pos : (0 : ℝ) < Fintype.card ι := zero_lt_one.trans hcard_gt
  have hnum_pos : 0 < (Fintype.card ι : ℝ) - 1 := sub_pos.mpr hcard_gt
  have hden₁_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * α₁ + 1) := by positivity
  have hden_lt :
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * α₁ + 1) <
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * α₂ + 1) :=
    mul_lt_mul_of_pos_left
      (add_lt_add_left (mul_lt_mul_of_pos_left hα₁₂ hcard_pos) 1) hcard_pos
  exact div_lt_div_of_pos_left hnum_pos hden₁_pos hden_lt

/-- The symmetric Dirichlet probability law depends weakly continuously on the concentration
parameter $\alpha \in (0, \infty)$. -/
theorem continuous_symmetricDirichletProbMeasure [Nonempty ι] :
    Continuous (symmetricDirichletProbMeasure ι) := by
  have h := Continuous.dirichletMeasure (T := Ioi (0 : ℝ)) (ι := ι)
    (a := fun α _ ↦ (α : ℝ)) (continuous_pi fun _ ↦ continuous_subtype_val) (fun α _ ↦ α.2)
  exact h

/-- As $\alpha \to +\infty$, the symmetric Dirichlet law $\mathrm{Dirichlet}(\alpha, \dots, \alpha)$
converges weakly to the Dirac point mass at `uniformWeightVector ι`. -/
theorem tendsto_symmetricDirichletProbMeasure_atTop [Nonempty ι] :
    Tendsto (symmetricDirichletProbMeasure ι) atTop
      (𝓝 (⟨Measure.dirac (uniformWeightVector ι), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp : ∀ i : ι, 0 < (uniformWeightSimplex ι).weights i := fun _ ↦ by
    rw [uniformWeightSimplex_weights]
    exact inv_pos.mpr hcard_pos
  have htop := TauCeti.Probability.tendsto_dirichletMeasure_concentration_atTop
    (uniformWeightSimplex ι) hp
  have hscale : Tendsto (fun α : Ioi (0 : ℝ) ↦
      (⟨(Fintype.card ι : ℝ) * (α : ℝ), mul_pos hcard_pos α.2⟩ : Ioi (0 : ℝ))) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    refine eventually_atTop.mpr
      ⟨⟨(b : ℝ) / (Fintype.card ι : ℝ), div_pos b.2 hcard_pos⟩, fun α hα ↦ ?_⟩
    change (b : ℝ) ≤ (Fintype.card ι : ℝ) * (α : ℝ)
    have hα' : (b : ℝ) / (Fintype.card ι : ℝ) ≤ (α : ℝ) := hα
    exact (div_le_iff₀' hcard_pos).mp hα'
  have hcomp := htop.comp hscale
  have hvec : (EuclideanSpace.equiv ι ℝ).symm (uniformWeightSimplex ι).weights =
      uniformWeightVector ι := rfl
  rw [hvec] at hcomp
  refine hcomp.congr fun α ↦ ?_
  apply Subtype.ext
  change TauCeti.Probability.dirichletMeasure
      (fun i ↦ ((Fintype.card ι : ℝ) * (α : ℝ)) * (uniformWeightSimplex ι).weights i) =
    symmetricDirichletMeasure ι (α : ℝ)
  rw [symmetricDirichletMeasure_def]
  congr 1
  ext i
  rw [uniformWeightSimplex_weights]
  field_simp [hcard_pos.ne']

/-- As $\alpha \to 0^+$ along `atBot` on `Ioi (0 : ℝ)`, the symmetric Dirichlet law converges
weakly to the uniform categorical distribution on the simplex vertices
`EuclideanSpace.basisFun ι ℝ`. -/
theorem tendsto_symmetricDirichletProbMeasure_atBot [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    Tendsto (symmetricDirichletProbMeasure ι) atBot
      (𝓝 ((TauCeti.Probability.categoricalMeasure (uniformWeightSimplexNNReal ι)).map
        (EuclideanSpace.basisFun ι ℝ)).toProbabilityMeasure) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pos_nn : (0 : ℝ≥0) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp : ∀ i : ι, 0 < (uniformWeightSimplexNNReal ι).weights i := fun _ ↦ by
    rw [uniformWeightSimplexNNReal_weights]
    exact inv_pos.mpr hcard_pos_nn
  have hbot := TauCeti.Probability.tendsto_dirichletMeasure_concentration_atBot
    (uniformWeightSimplexNNReal ι) hp
  have hscale : Tendsto (fun α : Ioi (0 : ℝ) ↦
      (⟨(Fintype.card ι : ℝ) * (α : ℝ), mul_pos hcard_pos α.2⟩ : Ioi (0 : ℝ))) atBot atBot := by
    rw [tendsto_atBot]
    intro b
    refine eventually_atBot.mpr
      ⟨⟨(b : ℝ) / (Fintype.card ι : ℝ), div_pos b.2 hcard_pos⟩, fun α hα ↦ ?_⟩
    change (Fintype.card ι : ℝ) * (α : ℝ) ≤ (b : ℝ)
    have hα' : (α : ℝ) ≤ (b : ℝ) / (Fintype.card ι : ℝ) := hα
    exact (le_div_iff₀' hcard_pos).mp hα'
  refine (hbot.comp hscale).congr fun α ↦ ?_
  apply Subtype.ext
  change TauCeti.Probability.dirichletMeasure
      (fun i ↦ ((Fintype.card ι : ℝ) * (α : ℝ)) *
        ((uniformWeightSimplexNNReal ι).weights i : ℝ)) =
    symmetricDirichletMeasure ι (α : ℝ)
  rw [symmetricDirichletMeasure_def]
  congr 1
  ext i
  simp only [uniformWeightSimplexNNReal_weights, NNReal.coe_inv, NNReal.coe_natCast]
  field_simp [hcard_pos.ne']

end SymmetricDirichlet

/-! ### Section 2.1: The Bayesian Bootstrap Predictive Distribution -/

section PredictiveDistribution

variable {ι X Y : Type*} [Fintype ι]

/-- Continuous radial retraction onto the closed unit ball of `EuclideanSpace ℝ ι`, used to
convert any continuous function on `EuclideanSpace ℝ ι` into a `BoundedContinuousFunction`
agreeing everywhere on the probability simplex (which lies inside the closed unit ball). -/
private def projUnitBall (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (max (1 : ℝ) ‖w‖)⁻¹ • w

private theorem continuous_projUnitBall : Continuous (projUnitBall (ι := ι)) := by
  unfold projUnitBall
  have h1 : Continuous (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) := continuous_const
  have hnorm : Continuous (fun w : EuclideanSpace ℝ ι ↦ ‖w‖) := continuous_norm
  have hscalar : Continuous (fun w : EuclideanSpace ℝ ι ↦ (max (1 : ℝ) ‖w‖)⁻¹) :=
    (h1.max hnorm).inv₀ fun w ↦ by linarith [le_max_left (1 : ℝ) ‖w‖]
  exact hscalar.smul continuous_id

private theorem projUnitBall_eq_self {w : EuclideanSpace ℝ ι} (hw : ‖w‖ ≤ 1) :
    projUnitBall w = w := by
  unfold projUnitBall
  rw [max_eq_left hw, inv_one, one_smul]

private theorem norm_projUnitBall_le_one (w : EuclideanSpace ℝ ι) : ‖projUnitBall w‖ ≤ 1 := by
  unfold projUnitBall
  have hpos : (0 : ℝ) < max (1 : ℝ) ‖w‖ := by linarith [le_max_left (1 : ℝ) ‖w‖]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right 1 ‖w‖

private theorem exists_bound_comp_projUnitBall {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ x y : EuclideanSpace ℝ ι, dist (g (projUnitBall x)) (g (projUnitBall y)) ≤ C := by
  have hcompact : IsCompact (g '' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).image hg
  obtain ⟨C, hC⟩ := hcompact.isBounded.subset_closedBall 0
  have hnorm_le : ∀ w : EuclideanSpace ℝ ι, ‖g (projUnitBall w)‖ ≤ max C 0 := fun w ↦ by
    have hmem : g (projUnitBall w) ∈ Metric.closedBall (0 : ℝ) C := by
      apply hC
      refine ⟨projUnitBall w, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_projUnitBall_le_one w
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C 0)
  refine ⟨2 * max C 0, fun x y ↦ ?_⟩
  calc dist (g (projUnitBall x)) (g (projUnitBall y))
      ≤ dist (g (projUnitBall x)) 0 + dist 0 (g (projUnitBall y)) := dist_triangle _ 0 _
    _ = ‖g (projUnitBall x)‖ + ‖g (projUnitBall y)‖ := by
        rw [dist_zero_right, dist_zero_left]
    _ ≤ max C 0 + max C 0 := add_le_add (hnorm_le x) (hnorm_le y)
    _ = 2 * max C 0 := by ring

private def toUnitBallBCF {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) :
    BoundedContinuousFunction (EuclideanSpace ℝ ι) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w ↦ g (projUnitBall w), hg.comp continuous_projUnitBall⟩
    (Classical.choose (exists_bound_comp_projUnitBall hg))
    (Classical.choose_spec (exists_bound_comp_projUnitBall hg))

private theorem toUnitBallBCF_apply {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g)
    (w : EuclideanSpace ℝ ι) :
    toUnitBallBCF hg w = g (projUnitBall w) := by
  rfl

private theorem integral_eq_integral_toUnitBallBCF {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Continuous g) (α : ℝ) :
    ∫ w, g w ∂symmetricDirichletMeasure ι α =
      ∫ w, toUnitBallBCF hg w ∂symmetricDirichletMeasure ι α := by
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_le_one_symmetricDirichletMeasure] with w hw
  rw [toUnitBallBCF_apply, projUnitBall_eq_self hw]

/-- The Bayesian bootstrap predictive distribution
$p_{\mathrm{BB},\alpha}(y^* \mid x^*, \mathcal{D}_n) =
\mathbb{E}_w[p(y^* \mid x^*, \mathcal{D}_n, w)]$ of Section 2.1 (line 46), where
$w \sim \mathrm{Dirichlet}(\alpha, \dots, \alpha)$ and $p(x^*, y^*, w)$ denotes the weighted-data
predictive density at test input $x^*$ and target value $y^*$. -/
def bayesianBootstrapPredictive (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x : X) (y : Y) : ℝ :=
  ∫ w, p x y w ∂symmetricDirichletMeasure ι α

/-- Defining formula for `bayesianBootstrapPredictive`. -/
theorem bayesianBootstrapPredictive_def (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x : X) (y : Y) :
    bayesianBootstrapPredictive α p x y = ∫ w, p x y w ∂symmetricDirichletMeasure ι α := by
  rfl

/-- If $w \mapsto p(x, y, w)$ is continuous on `EuclideanSpace ℝ ι`, then it is integrable under
`symmetricDirichletMeasure ι α` for every $\alpha > 0$. -/
theorem integrable_of_continuous_symmetricDirichletMeasure [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) :
    Integrable g (symmetricDirichletMeasure ι α) := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  have hbcf : Integrable (fun w ↦ toUnitBallBCF hg w) (symmetricDirichletMeasure ι α) :=
    (toUnitBallBCF hg).integrable (symmetricDirichletMeasure ι α)
  refine hbcf.congr ?_
  filter_upwards [ae_norm_le_one_symmetricDirichletMeasure] with w hw
  rw [toUnitBallBCF_apply, projUnitBall_eq_self hw]

/-- If the weighted predictive density $p(x^*, y^*, w)$ is nonnegative for all weights $w$, then
`bayesianBootstrapPredictive α p x y` is nonnegative. -/
theorem bayesianBootstrapPredictive_nonneg (α : ℝ) (p : X → Y → EuclideanSpace ℝ ι → ℝ)
    (x : X) (y : Y) (hp : ∀ w, 0 ≤ p x y w) :
    0 ≤ bayesianBootstrapPredictive α p x y :=
  integral_nonneg hp

/-- Lower bound on `bayesianBootstrapPredictive` for continuous $w \mapsto p(x, y, w)$ when
$c \le p(x, y, w)$ on the open simplex. -/
theorem le_bayesianBootstrapPredictive [Nonempty ι] {α c : ℝ} (hα : 0 < α)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y)
    (hcont : Continuous (p x y))
    (hle : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 → c ≤ p x y w) :
    c ≤ bayesianBootstrapPredictive α p x y := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  rw [bayesianBootstrapPredictive_def]
  have hconst : ∫ _ : EuclideanSpace ℝ ι, c ∂symmetricDirichletMeasure ι α = c := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hconst]
  refine integral_mono_ae (integrable_const c)
    (integrable_of_continuous_symmetricDirichletMeasure hα hcont) ?_
  filter_upwards [ae_pos_symmetricDirichletMeasure, ae_sum_eq_one_symmetricDirichletMeasure]
    with w hpos hsum
  exact hle w hpos hsum

/-- Upper bound on `bayesianBootstrapPredictive` for continuous $w \mapsto p(x, y, w)$ when
$p(x, y, w) \le C$ on the open simplex. -/
theorem bayesianBootstrapPredictive_le [Nonempty ι] {α C : ℝ} (hα : 0 < α)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y)
    (hcont : Continuous (p x y))
    (hle : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 → p x y w ≤ C) :
    bayesianBootstrapPredictive α p x y ≤ C := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  rw [bayesianBootstrapPredictive_def]
  have hconst : ∫ _ : EuclideanSpace ℝ ι, C ∂symmetricDirichletMeasure ι α = C := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hconst]
  refine integral_mono_ae (integrable_of_continuous_symmetricDirichletMeasure hα hcont)
    (integrable_const C) ?_
  filter_upwards [ae_pos_symmetricDirichletMeasure, ae_sum_eq_one_symmetricDirichletMeasure]
    with w hpos hsum
  exact hle w hpos hsum

/-- Strict positivity of `bayesianBootstrapPredictive α p x y` for $\alpha > 0$ when
$w \mapsto p(x, y, w)$ is continuous and strictly positive on the open simplex. -/
theorem bayesianBootstrapPredictive_pos [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y)
    (hcont : Continuous (p x y))
    (hpos : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 → 0 < p x y w) :
    0 < bayesianBootstrapPredictive α p x y := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  rw [bayesianBootstrapPredictive_def]
  refine (integral_pos_iff_support_of_nonneg_ae ?_
    (integrable_of_continuous_symmetricDirichletMeasure hα hcont)).mpr ?_
  · filter_upwards [ae_pos_symmetricDirichletMeasure, ae_sum_eq_one_symmetricDirichletMeasure]
      with w hw1 hw2
    exact (hpos w hw1 hw2).le
  · have hae : ∀ᵐ w ∂symmetricDirichletMeasure ι α, w ∈ Function.support (p x y) := by
      filter_upwards [ae_pos_symmetricDirichletMeasure, ae_sum_eq_one_symmetricDirichletMeasure]
        with w hw1 hw2
      exact (hpos w hw1 hw2).ne'
    have hcompl : symmetricDirichletMeasure ι α (Function.support (p x y))ᶜ = 0 :=
      ae_iff.mp hae
    have huniv : symmetricDirichletMeasure ι α Set.univ = 1 := measure_univ
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have hle : symmetricDirichletMeasure ι α Set.univ ≤
        symmetricDirichletMeasure ι α (Function.support (p x y)) +
          symmetricDirichletMeasure ι α (Function.support (p x y))ᶜ := by
      calc symmetricDirichletMeasure ι α Set.univ
          = symmetricDirichletMeasure ι α
              (Function.support (p x y) ∪ (Function.support (p x y))ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ _ := measure_union_le _ _
    rw [huniv, hzero, hcompl, add_zero] at hle
    exact not_le_of_gt zero_lt_one hle

/-- When the weighted predictive density is independent of $w$, the Bayesian bootstrap predictive
distribution for $\alpha > 0$ on a nonempty dataset equals that constant density. -/
theorem bayesianBootstrapPredictive_const [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (p₀ : X → Y → ℝ) (x : X) (y : Y) :
    bayesianBootstrapPredictive (ι := ι) α (fun x' y' _ ↦ p₀ x' y') x y = p₀ x y := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  rw [bayesianBootstrapPredictive_def, integral_const, probReal_univ, one_smul]

/-- For any predictive functional that is affine in the Dirichlet weights around the uniform weight
vector $u_\iota$, i.e.
$p(x, y, w) = p_0(x, y) + \sum_{i \in \iota} (w_i - |\iota|^{-1}) g_i(x, y)$,
its Bayesian bootstrap expectation under $w \sim \mathrm{Dirichlet}(\alpha, \dots, \alpha)$
($\alpha > 0$) coincides with the uniform-weight value $p_0(x, y)$. -/
theorem bayesianBootstrapPredictive_affine [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (p₀ : X → Y → ℝ) (g : ι → X → Y → ℝ) (x : X) (y : Y) :
    bayesianBootstrapPredictive α
      (fun x' y' (w : EuclideanSpace ℝ ι) ↦
        p₀ x' y' + ∑ i : ι, (w i - (Fintype.card ι : ℝ)⁻¹) * g i x' y') x y = p₀ x y := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  have hint_term : ∀ i : ι,
      Integrable (fun w : EuclideanSpace ℝ ι ↦ (w i - (Fintype.card ι : ℝ)⁻¹) * g i x y)
        (symmetricDirichletMeasure ι α) := fun i ↦
    ((integrable_eval_symmetricDirichletMeasure i).sub (integrable_const _)).mul_const _
  rw [bayesianBootstrapPredictive_def,
    integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ ↦ hint_term i),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ (fun i _ ↦ hint_term i)]
  have hzero : ∀ i : ι,
      ∫ w : EuclideanSpace ℝ ι, (w i - (Fintype.card ι : ℝ)⁻¹) * g i x y
        ∂symmetricDirichletMeasure ι α = 0 := fun i ↦ by
    rw [integral_mul_const, integral_sub_inv_card_symmetricDirichletMeasure hα i, zero_mul]
  simp [hzero]

/-- Fubini normalization of the Bayesian bootstrap predictive density: if for each weight vector
$w$ outside a null set, $y \mapsto p(x, y, w)$ integrates to $1$ with respect to a $\sigma$-finite
reference measure $\nu$ on $Y$, and $(y, w) \mapsto p(x, y, w)$ is integrable on
$\nu \times \mathrm{Dir}(\alpha)$ ($\alpha > 0$), then `bayesianBootstrapPredictive α p x`
integrates to $1$ with respect to $\nu$. -/
theorem integral_bayesianBootstrapPredictive_eq_one [Nonempty ι] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {α : ℝ} (hα : 0 < α)
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X)
    (hint : Integrable (Function.uncurry (p x)) (ν.prod (symmetricDirichletMeasure ι α)))
    (hnorm : ∀ᵐ w ∂symmetricDirichletMeasure ι α, ∫ y, p x y w ∂ν = 1) :
    ∫ y, bayesianBootstrapPredictive α p x y ∂ν = 1 := by
  let _ : IsProbabilityMeasure (symmetricDirichletMeasure ι α) :=
    isProbabilityMeasure_symmetricDirichletMeasure hα
  simp only [bayesianBootstrapPredictive_def]
  rw [integral_integral_swap hint, integral_congr_ae hnorm, integral_const, probReal_univ,
    one_smul]

/-- For any continuous weighted predictive model $w \mapsto p(x, y, w)$, the Bayesian bootstrap
predictive density $\alpha \mapsto p_{\mathrm{BB},\alpha}(y \mid x)$ is continuous on $(0, \infty)$.
-/
theorem continuousOn_bayesianBootstrapPredictive [Nonempty ι]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y) (hcont : Continuous (p x y)) :
    ContinuousOn (fun α : ℝ ↦ bayesianBootstrapPredictive α p x y) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp
    (continuous_symmetricDirichletProbMeasure (ι := ι))) (toUnitBallBCF hcont)
  refine h.congr fun α ↦ ?_
  simp only [domRestrict_apply, bayesianBootstrapPredictive_def,
    coe_symmetricDirichletProbMeasure]
  exact (integral_eq_integral_toUnitBallBCF hcont (α : ℝ)).symm

/-- As $\alpha \to +\infty$, `bayesianBootstrapPredictive α p x y` converges to the uniform-weight
predictive value $p(x, y, u_\iota)$ whenever $w \mapsto p(x, y, w)$ is continuous. -/
theorem tendsto_bayesianBootstrapPredictive_atTop [Nonempty ι]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y) (hcont : Continuous (p x y)) :
    Tendsto (fun α : ℝ ↦ bayesianBootstrapPredictive α p x y) atTop
      (𝓝 (p x y (uniformWeightVector ι))) := by
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_symmetricDirichletProbMeasure_atTop (ι := ι))) (toUnitBallBCF hcont)
  have hlim : (∫ w, toUnitBallBCF hcont w ∂Measure.dirac (uniformWeightVector ι)) =
      p x y (uniformWeightVector ι) := by
    rw [integral_dirac, toUnitBallBCF_apply,
      projUnitBall_eq_self (norm_uniformWeightVector_le_one ι)]
  simp only [ProbabilityMeasure.coe_mk, coe_symmetricDirichletProbMeasure, hlim] at hweak
  rw [Metric.tendsto_atTop] at hweak ⊢
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := hweak ε hε
  refine ⟨(a₀ : ℝ), fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le a₀.2 hα
  have h := ha₀ ⟨α, hα_pos⟩ hα
  rwa [bayesianBootstrapPredictive_def, integral_eq_integral_toUnitBallBCF hcont α]

/-- As $\alpha \to 0^+$, `bayesianBootstrapPredictive α p x y` converges to the uniform average
$|\iota|^{-1} \sum_{i \in \iota} p(x, y, e_i)$ over the simplex vertices whenever
$w \mapsto p(x, y, w)$ is continuous. -/
theorem tendsto_bayesianBootstrapPredictive_atBot [Nonempty ι]
    (p : X → Y → EuclideanSpace ℝ ι → ℝ) (x : X) (y : Y) (hcont : Continuous (p x y)) :
    Tendsto (fun α : ℝ ↦ bayesianBootstrapPredictive α p x y) (𝓝[>] 0)
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p x y (EuclideanSpace.basisFun ι ℝ i))) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_symmetricDirichletProbMeasure_atBot (ι := ι))) (toUnitBallBCF hcont)
  have hlim : (∫ w, toUnitBallBCF hcont w
      ∂((TauCeti.Probability.categoricalMeasure (uniformWeightSimplexNNReal ι)).map
        (EuclideanSpace.basisFun ι ℝ))) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p x y (EuclideanSpace.basisFun ι ℝ i) := by
    rw [integral_map (measurable_of_finite _).aemeasurable
      (toUnitBallBCF hcont).continuous.aestronglyMeasurable,
      TauCeti.Probability.integral_categoricalMeasure, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [uniformWeightSimplexNNReal_weights, NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul]
    congr 1
    rw [toUnitBallBCF_apply, projUnitBall_eq_self]
    rw [(EuclideanSpace.basisFun ι ℝ).orthonormal.1 i]
  simp only [Measure.coe_toProbabilityMeasure, coe_symmetricDirichletProbMeasure, hlim] at hweak
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hweak ε hε)
  refine ⟨(a₀ : ℝ), a₀.2, fun α hα_pos hα_lt ↦ ?_⟩
  have hle : (⟨α, hα_pos⟩ : Ioi (0 : ℝ)) ≤ a₀ := by
    change α ≤ (a₀ : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hα_lt
    exact hα_lt.le
  have h := ha₀ ⟨α, hα_pos⟩ hle
  rwa [bayesianBootstrapPredictive_def, integral_eq_integral_toUnitBallBCF hcont α]

end PredictiveDistribution

end Papers.arxiv_2508_01418

end

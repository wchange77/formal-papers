module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.LocalLogLipschitz
public import Papers.arxiv_2411_09655.ProblemSetting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical ODE Perturbation Theory and Weighted Logarithmic-Lipschitz Error Bounds

Componentwise and norm model-error predicates, Euclidean weighted $Q$-inner products and $Q$-norms,
coupled global and local $Q$-logarithmic Lipschitz constants, signed $L^1$ differential comparison
lemmas, repaired Grönwall-type trajectory perturbation bounds for coupled Carathéodory ODEs with
state-dependent component functions, and linearized matrix logarithmic norm approximations via
symmetric Cholesky congruence eigenvalues:
$$
  \|\widehat{x}(t) - x_*(t)\|_Q \le
    L \int_{t_0}^t \epsilon\bigl(s, \widehat{x}(s)\bigr)
      \exp\!\left(\int_s^t L_Q[\tau, f, g_*]\bigl(\widehat{x}(\tau)\bigr)\,d\tau\right) ds.
$$

## Main declarations

* **Model error predicates**: `Papers.arxiv_2411_09655.HasComponentwiseModelErrorBound`,
  `Papers.arxiv_2411_09655.HasNormModelErrorBound`,
  `Papers.arxiv_2411_09655.HasQNormModelErrorBound`,
  `Papers.arxiv_2411_09655.HasComponentwiseModelErrorBound.hasNormModelErrorBound`.
* **Euclidean $Q$-geometry & coupled $Q$-logarithmic Lipschitz constants**:
  `Papers.arxiv_2411_09655.euclidQInner`, `Papers.arxiv_2411_09655.euclidQNormSq`,
  `Papers.arxiv_2411_09655.euclidQNorm`, `Papers.arxiv_2411_09655.IsCoupledQLipschitz`,
  `Papers.arxiv_2411_09655.IsCoupledLocalOneSidedQLipschitzOn`,
  `Papers.arxiv_2411_09655.IsCoupledLocalOneSidedQLipschitz`,
  `Papers.arxiv_2411_09655.coupledGlobalQLogLip`,
  `Papers.arxiv_2411_09655.coupledLocalQLogLipOn`,
  `Papers.arxiv_2411_09655.coupledLocalQLogLip`,
  `Papers.arxiv_2411_09655.euclidQInner_sub_le_coupledLocalQLogLipOn`,
  `Papers.arxiv_2411_09655.euclidQInner_sub_le_coupledLocalQLogLip`,
  `Papers.arxiv_2411_09655.coupledLocalQLogLip_le_coupledGlobalQLogLip`.
* **Comparison & trajectory perturbation bounds**:
  `Papers.arxiv_2411_09655.le_integral_exp_add_of_differentiableOn_Icc_zero`,
  `Papers.arxiv_2411_09655.le_integral_exp_add_of_differentiableOn_Icc`,
  `Papers.arxiv_2411_09655.le_integral_exp_add_of_absolutelyContinuousOnInterval`,
  `Papers.arxiv_2411_09655.memLp_top_of_isComponentODESolOn`,
  `Papers.arxiv_2411_09655.ae_mem_closedBall_eLpNorm_of_isComponentODESolOn`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_coupledLocalQLogLipOn`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_hasNormModelErrorBound`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_componentSpace`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_componentSpace_qNorm`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_componentSpace_sameDim`,
  `Papers.arxiv_2411_09655.euclidQNorm_sub_le_of_componentSpace_zero`.
* **Linearized matrix logarithmic norm, Cholesky spectrum & witnesses**:
  `Papers.arxiv_2411_09655.approxLocalQLogLip`,
  `Papers.arxiv_2411_09655.approxLocalQLogLip_eq_sup'_eigenvalues_symmCongrPart`,
  `Papers.arxiv_2411_09655.approxLocalQLogLip_eq_sup'_eigenvalues_cholesky`,
  `Papers.arxiv_2411_09655.abs_euclidQInner_div_sub_le`,
  `Papers.arxiv_2411_09655.coupledLocalQLogLipOn_le_approxLocalQLogLip_add_mul`,
  `Papers.arxiv_2411_09655.hasFDerivAt_coupled`,
  `Papers.arxiv_2411_09655.abs_euclidQInner_div_sub_le_of_fderiv_lipschitz`,
  `Papers.arxiv_2411_09655.modelErrorBound_witness_fin_two`,
  `Papers.arxiv_2411_09655.perturbation_bound_dissipative_witness_fin_two`.

## Source correspondence

* `M172956.tex`:
  - `\label{sec:ODE_error}`, `\label{eq:g-error}` (`M172956.tex:632–663`):
    `HasComponentwiseModelErrorBound`, `HasNormModelErrorBound`, `HasQNormModelErrorBound`,
    `HasComponentwiseModelErrorBound.hasNormModelErrorBound`.
  - `\label{sec:ODE_perturbation}`, `\label{eq:logarithmic-norm-local}` (`M172956.tex:669–698`):
    `euclidQInner`, `euclidQNormSq`, `euclidQNorm`, `coupledGlobalQLogLip`,
    `coupledLocalQLogLipOn`, `coupledLocalQLogLip`, `euclidQInner_sub_le_coupledLocalQLogLipOn`,
    `euclidQInner_sub_le_coupledLocalQLogLip`, `coupledLocalQLogLip_le_coupledGlobalQLogLip`.
  - `\label{lem:comparison}` (`M172956.tex:702–712`):
    `le_integral_exp_add_of_differentiableOn_Icc_zero`,
    `le_integral_exp_add_of_differentiableOn_Icc`,
    `le_integral_exp_add_of_absolutelyContinuousOnInterval`.
  - `\label{thm:error-estimate-comparison-lemma}`,
    `\label{eq:error-estimate-comparison-lemma}` (`M172956.tex:719–758`):
    `euclidQNorm_sub_le_of_coupledLocalQLogLipOn`, `euclidQNorm_sub_le_of_hasNormModelErrorBound`,
    `euclidQNorm_sub_le_of_componentSpace`, `euclidQNorm_sub_le_of_componentSpace_qNorm`,
    `euclidQNorm_sub_le_of_componentSpace_sameDim`, `euclidQNorm_sub_le_of_componentSpace_zero`.
  - `\label{eq:logarithmic-norm-local-deriv}` (`M172956.tex:760–794`):
    `approxLocalQLogLip`, `approxLocalQLogLip_eq_sup'_eigenvalues_symmCongrPart`,
    `approxLocalQLogLip_eq_sup'_eigenvalues_cholesky`, `abs_euclidQInner_div_sub_le`,
    `coupledLocalQLogLipOn_le_approxLocalQLogLip_add_mul`, `hasFDerivAt_coupled`,
    `abs_euclidQInner_div_sub_le_of_fderiv_lipschitz`.

## Formalization Notes

1. **`M172956.tex:731–733`**: `\eqref{eq:IVP}` sets
   initial data at `t₀`, yet `\eqref{eq:error-estimate-comparison-lemma}` integrates from `0` to `t`
   (`\eqref{eq:uniformly-lipschitz}` also writes `‖g₁ - g₂‖_Q` for `Q ∈ ℝ^{n_x × n_x}`). Refuted on
   `I = (-1, 1)` by
   `Papers.arxiv_2411_09655.Errata.error_estimate_counterexample_lower_limit_zero`
   (`Papers/arxiv_2411_09655/ErrataCounterexamples.lean`); repaired here from `t₀` to `t` across
   `Icc t₀ t_f`, alongside the `κ = ι` `Q`-norm and `t₀ = 0` specializations.
2. **`M172956.tex:702–712`**: open-interval differentiability requires
   endpoint continuity (line 710 also has a stray `ds`), and a.e. differentiability requires
   `AbsolutelyContinuousOnInterval`; see `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. Euclidean $Q$-inner product, $Q$-norm, and model error bound predicates -/

section EuclidQNorm

variable {ι : Type*} [Fintype ι]

/-- Euclidean wrapper for the weighted bilinear pairing `xᵀ Q y` on `EuclideanSpace ℝ ι`. -/
def euclidQInner (Q : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.qInner Q x.ofLp y.ofLp
theorem euclidQInner_def (Q : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    euclidQInner Q x y = Matrix.qInner Q x.ofLp y.ofLp := rfl

/-- Euclidean wrapper for the squared weighted quadratic form `xᵀ Q x` on `EuclideanSpace ℝ ι`. -/
def euclidQNormSq (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ := Matrix.qNormSq Q x.ofLp
theorem euclidQNormSq_def (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNormSq Q x = Matrix.qNormSq Q x.ofLp := rfl

/-- Euclidean wrapper for the weighted quadratic norm `√(xᵀ Q x)` on `EuclideanSpace ℝ ι`. -/
noncomputable def euclidQNorm (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.qNorm Q x.ofLp
theorem euclidQNorm_def (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNorm Q x = Matrix.qNorm Q x.ofLp := rfl

/-- Identification `euclidQNormSq Q x = euclidQInner Q x x`. -/
theorem euclidQNormSq_eq_euclidQInner (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNormSq Q x = euclidQInner Q x x := by
  rw [euclidQNormSq_def, Matrix.qNormSq_def, euclidQInner_def]

/-- Bridge between `euclidQNorm` and `Matrix.weightedNorm` on `EuclideanSpace ℝ ι`. -/
theorem euclidQNorm_eq_weightedNorm [DecidableEq ι] (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNorm Q x = Matrix.weightedNorm Q x := by
  rw [euclidQNorm_def, Matrix.qNorm_eq_weightedNorm, WithLp.toLp_ofLp]

@[simp, grind =] theorem euclidQInner_one [DecidableEq ι] (x y : EuclideanSpace ℝ ι) :
    euclidQInner (1 : Matrix ι ι ℝ) x y = ⟪x, y⟫_ℝ := by
  rw [euclidQInner_def, Matrix.qInner_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
@[simp, grind =] theorem euclidQNormSq_one [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    euclidQNormSq (1 : Matrix ι ι ℝ) x = ‖x‖ ^ 2 := by
  rw [euclidQNormSq_eq_euclidQInner, euclidQInner_one, real_inner_self_eq_norm_sq]
@[simp, grind =] theorem euclidQNorm_one [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    euclidQNorm (1 : Matrix ι ι ℝ) x = ‖x‖ := by
  rw [euclidQNorm_eq_weightedNorm, Matrix.weightedNorm_one]
@[simp, grind =] theorem euclidQInner_zero_left (Q : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    euclidQInner Q 0 y = 0 := by rw [euclidQInner_def, WithLp.ofLp_zero, Matrix.qInner_zero_left]
@[simp, grind =] theorem euclidQInner_zero_right (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQInner Q x 0 = 0 := by rw [euclidQInner_def, WithLp.ofLp_zero, Matrix.qInner_zero_right]
@[simp, grind =] theorem euclidQNormSq_zero (Q : Matrix ι ι ℝ) : euclidQNormSq Q 0 = 0 := by
  rw [euclidQNormSq_def, WithLp.ofLp_zero, Matrix.qNormSq_zero]
@[simp, grind =] theorem euclidQNorm_zero (Q : Matrix ι ι ℝ) : euclidQNorm Q 0 = 0 := by
  rw [euclidQNorm_def, WithLp.ofLp_zero, Matrix.qNorm_zero]
@[simp, grind =] theorem euclidQNorm_neg (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNorm Q (-x) = euclidQNorm Q x := by
  rw [euclidQNorm_def, WithLp.ofLp_neg, Matrix.qNorm_neg, ← euclidQNorm_def]
@[simp, grind =] theorem euclidQNorm_smul (Q : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQNorm Q (c • x) = |c| * euclidQNorm Q x := by
  rw [euclidQNorm_def, WithLp.ofLp_smul, Matrix.qNorm_smul, ← euclidQNorm_def]

/-- Symmetry of `euclidQInner` for a symmetric weight matrix `Q`. -/
theorem euclidQInner_symm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (x y : EuclideanSpace ℝ ι) :
    euclidQInner Q x y = euclidQInner Q y x := by
  rw [euclidQInner_def, euclidQInner_def, Matrix.qInner_symm hQ]
/-- Nonnegativity of `euclidQNormSq Q x` for positive-semidefinite `Q`. -/
theorem euclidQNormSq_nonneg {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ euclidQNormSq Q x := Matrix.qNormSq_nonneg hQ x.ofLp
/-- Unconditional nonnegativity of `euclidQNorm Q x`. -/
theorem euclidQNorm_nonneg (Q : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : 0 ≤ euclidQNorm Q x :=
  Matrix.qNorm_nonneg Q x.ofLp
/-- Squared-norm identity `euclidQNorm Q x ^ 2 = euclidQNormSq Q x` for `Q.PosSemidef`. -/
theorem euclidQNorm_sq {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ ι) :
    euclidQNorm Q x ^ 2 = euclidQNormSq Q x := Matrix.qNorm_sq hQ x.ofLp
/-- Definiteness `euclidQNorm Q x = 0 ↔ x = 0` for positive-definite `Q`. -/
theorem euclidQNorm_eq_zero_iff {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {x : EuclideanSpace ℝ ι} :
    euclidQNorm Q x = 0 ↔ x = 0 := by
  rw [euclidQNorm_def, Matrix.qNorm_eq_zero_iff hQ, WithLp.ofLp_eq_zero]
/-- Strict positivity `0 < euclidQNorm Q x` for positive-definite `Q` and `x ≠ 0`. -/
theorem euclidQNorm_pos {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < euclidQNorm Q x := Matrix.qNorm_pos hQ (fun h ↦ hx (WithLp.ofLp_injective 2 h))
/-- Weighted Cauchy–Schwarz inequality for `euclidQInner` under `Q.PosSemidef`. -/
theorem abs_euclidQInner_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    |euclidQInner Q x y| ≤ euclidQNorm Q x * euclidQNorm Q y :=
  Matrix.abs_qInner_le_qNorm_mul_qNorm hQ x.ofLp y.ofLp
/-- Subadditivity of `euclidQNorm` for positive-semidefinite `Q`. -/
theorem euclidQNorm_add_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    euclidQNorm Q (x + y) ≤ euclidQNorm Q x + euclidQNorm Q y :=
  Matrix.qNorm_add_le hQ x.ofLp y.ofLp
/-- Subtractive triangle inequality for `euclidQNorm` under `Q.PosSemidef`. -/
theorem euclidQNorm_sub_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    euclidQNorm Q (x - y) ≤ euclidQNorm Q x + euclidQNorm Q y :=
  Matrix.qNorm_sub_le hQ x.ofLp y.ofLp

end EuclidQNorm

section ModelErrorPredicates

/-- Componentwise model-error bound on `Ioo t₀ t_f × Ω`: for a.e. `t ∈ Ioo t₀ t_f`, every `x ∈ Ω`,
and every `j : κ`, `|g_hat t x j - g_star t x j| ≤ eps t x j`. -/
def HasComponentwiseModelErrorBound {ι κ : Type*} (t₀ t_f : ℝ) (Ω : Set (EuclideanSpace ℝ ι))
    (g_hat g_star eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ∀ j : κ, |g_hat t x j - g_star t x j| ≤ eps t x j
theorem hasComponentwiseModelErrorBound_def {ι κ : Type*} (t₀ t_f : ℝ)
    (Ω : Set (EuclideanSpace ℝ ι))
    (g_hat g_star eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :
    HasComponentwiseModelErrorBound t₀ t_f Ω g_hat g_star eps =
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ∀ j : κ,
        |g_hat t x j - g_star t x j| ≤ eps t x j) := rfl

section ComponentwiseAPI

variable {ι κ : Type*} {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
  {g_hat g_star eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}

@[simp, grind =] theorem hasComponentwiseModelErrorBound_iff :
    HasComponentwiseModelErrorBound t₀ t_f Ω g_hat g_star eps ↔
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ∀ j : κ,
        |g_hat t x j - g_star t x j| ≤ eps t x j := Iff.rfl
/-- Symmetry of `HasComponentwiseModelErrorBound` in `g_hat` and `g_star`. -/
theorem HasComponentwiseModelErrorBound.symm
    (h : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat g_star eps) :
    HasComponentwiseModelErrorBound t₀ t_f Ω g_star g_hat eps :=
  h.mono fun _ ht x hx j ↦ by rw [abs_sub_comm]; exact ht x hx j
/-- Trajectory specialization of `HasComponentwiseModelErrorBound` along `x` valued in `Ω`. -/
theorem HasComponentwiseModelErrorBound.ae_along
    (h : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat g_star eps)
    {x : ℝ → EuclideanSpace ℝ ι} (hx : ∀ t ∈ Icc t₀ t_f, x t ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ j : κ,
      |g_hat t (x t) j - g_star t (x t) j| ≤ eps t (x t) j := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hm j
  exact ht (x t) (hx t (Ioo_subset_Icc_self hm)) j

end ComponentwiseAPI

/-- Norm model-error bound on `Ioo t₀ t_f × Ω`: for a.e. `t ∈ Ioo t₀ t_f` and every `x ∈ Ω`,
`‖g_hat t x - g_star t x‖ ≤ eps t x`. -/
def HasNormModelErrorBound {ι G : Type*} [SeminormedAddCommGroup G] (t₀ t_f : ℝ)
    (Ω : Set (EuclideanSpace ℝ ι)) (g_hat g_star : ℝ → EuclideanSpace ℝ ι → G)
    (eps : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ‖g_hat t x - g_star t x‖ ≤ eps t x
theorem hasNormModelErrorBound_def {ι G : Type*} [SeminormedAddCommGroup G] (t₀ t_f : ℝ)
    (Ω : Set (EuclideanSpace ℝ ι)) (g_hat g_star : ℝ → EuclideanSpace ℝ ι → G)
    (eps : ℝ → EuclideanSpace ℝ ι → ℝ) :
    HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps =
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ‖g_hat t x - g_star t x‖ ≤ eps t x) := rfl

section NormErrorAPI

variable {ι G : Type*} [SeminormedAddCommGroup G] {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
  {g_hat g_star : ℝ → EuclideanSpace ℝ ι → G} {eps : ℝ → EuclideanSpace ℝ ι → ℝ}

@[simp, grind =] theorem hasNormModelErrorBound_iff :
    HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps ↔
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, ‖g_hat t x - g_star t x‖ ≤ eps t x := Iff.rfl
/-- Symmetry of `HasNormModelErrorBound` in `g_hat` and `g_star`. -/
theorem HasNormModelErrorBound.symm (h : HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps) :
    HasNormModelErrorBound t₀ t_f Ω g_star g_hat eps :=
  h.mono fun _ ht x hx ↦ by rw [norm_sub_rev]; exact ht x hx
/-- Trajectory specialization of `HasNormModelErrorBound` along `x` valued in `Ω`. -/
theorem HasNormModelErrorBound.ae_along (h : HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps)
    {x : ℝ → EuclideanSpace ℝ ι} (hx : ∀ t ∈ Icc t₀ t_f, x t ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ‖g_hat t (x t) - g_star t (x t)‖ ≤ eps t (x t) := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hm
  exact ht (x t) (hx t (Ioo_subset_Icc_self hm))

end NormErrorAPI

/-- Every componentwise model-error bound on `EuclideanSpace ℝ κ` (`[Fintype κ]`) induces a
Euclidean norm model-error bound with scalar majorant `(t, x) ↦ ‖eps t x‖`. -/
theorem HasComponentwiseModelErrorBound.hasNormModelErrorBound {ι κ : Type*} [Fintype κ]
    {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (h : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat g_star eps) :
    HasNormModelErrorBound t₀ t_f Ω g_hat g_star (fun t x ↦ ‖eps t x‖) := by
  filter_upwards [h] with t ht x hx
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj := ht x hx j
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hj)]
  exact pow_le_pow_left₀ (abs_nonneg _) hj 2

/-- Weighted `Q_G`-norm model-error bound on `Ioo t₀ t_f × Ω`. -/
def HasQNormModelErrorBound {ι κ : Type*} [Fintype κ] (Q_G : Matrix κ κ ℝ) (t₀ t_f : ℝ)
    (Ω : Set (EuclideanSpace ℝ ι)) (g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (eps : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, euclidQNorm Q_G (g_hat t x - g_star t x) ≤ eps t x
theorem hasQNormModelErrorBound_def {ι κ : Type*} [Fintype κ] (Q_G : Matrix κ κ ℝ) (t₀ t_f : ℝ)
    (Ω : Set (EuclideanSpace ℝ ι)) (g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (eps : ℝ → EuclideanSpace ℝ ι → ℝ) :
    HasQNormModelErrorBound Q_G t₀ t_f Ω g_hat g_star eps =
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω,
        euclidQNorm Q_G (g_hat t x - g_star t x) ≤ eps t x) := rfl
@[simp, grind =] theorem hasQNormModelErrorBound_iff {ι κ : Type*} [Fintype κ]
    {Q_G : Matrix κ κ ℝ} {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {eps : ℝ → EuclideanSpace ℝ ι → ℝ} :
    HasQNormModelErrorBound Q_G t₀ t_f Ω g_hat g_star eps ↔
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω,
        euclidQNorm Q_G (g_hat t x - g_star t x) ≤ eps t x := Iff.rfl
@[grind =] theorem hasQNormModelErrorBound_one_iff {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {eps : ℝ → EuclideanSpace ℝ ι → ℝ} :
    HasQNormModelErrorBound (1 : Matrix κ κ ℝ) t₀ t_f Ω g_hat g_star eps ↔
      HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps := by
  simp only [hasQNormModelErrorBound_iff, hasNormModelErrorBound_iff, euclidQNorm_one]

/-- Trajectory specialization of `HasQNormModelErrorBound` along `x` valued in `Ω`. -/
theorem HasQNormModelErrorBound.ae_along {ι κ : Type*} [Fintype κ] {Q_G : Matrix κ κ ℝ}
    {t₀ t_f : ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {eps : ℝ → EuclideanSpace ℝ ι → ℝ} (h : HasQNormModelErrorBound Q_G t₀ t_f Ω g_hat g_star eps)
    {x : ℝ → EuclideanSpace ℝ ι} (hx : ∀ t ∈ Icc t₀ t_f, x t ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      euclidQNorm Q_G (g_hat t (x t) - g_star t (x t)) ≤ eps t (x t) := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hm
  exact ht (x t) (hx t (Ioo_subset_Icc_self hm))

end ModelErrorPredicates

/-! ### 2. Coupled global and local $Q$-logarithmic Lipschitz constants -/

private lemma image_ofLp_univ (ι : Type*) :
    WithLp.ofLp '' (Set.univ : Set (EuclideanSpace ℝ ι)) = (Set.univ : Set (ι → ℝ)) := by
  ext u; exact ⟨fun _ ↦ mem_univ u, fun _ ↦ ⟨WithLp.toLp 2 u, mem_univ _, rfl⟩⟩

section CoupledQLogLipschitz

variable {ι G : Type*} [Fintype ι]

/-- Global spatial $Q$-Lipschitz predicate for `x ↦ f(t, x, g_*(t, x))` at time `t`. -/
def IsCoupledQLipschitz (Q : Matrix ι ι ℝ) (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) : Prop :=
  Matrix.IsQLipschitz Q (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp)
theorem isCoupledQLipschitz_def (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) :
    IsCoupledQLipschitz Q f g_star t = Matrix.IsQLipschitz Q
      (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) := rfl

/-- Local domain-restricted one-sided $Q$-Lipschitz predicate on `Ω` at anchor `y` for
`x ↦ f(t, x, g_*(t, x))`. -/
def IsCoupledLocalOneSidedQLipschitzOn (Q : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) : Prop :=
  Matrix.IsLocalOneSidedQLipschitzOn Q (WithLp.ofLp '' Ω)
    (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp
theorem isCoupledLocalOneSidedQLipschitzOn_def (Q : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    IsCoupledLocalOneSidedQLipschitzOn Q Ω f g_star t y =
      Matrix.IsLocalOneSidedQLipschitzOn Q (WithLp.ofLp '' Ω)
        (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp := rfl

/-- Whole-space local one-sided $Q$-Lipschitz predicate at anchor `y` for
`x ↦ f(t, x, g_*(t, x))`. -/
def IsCoupledLocalOneSidedQLipschitz (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) : Prop :=
  Matrix.IsLocalOneSidedQLipschitz Q
    (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp
theorem isCoupledLocalOneSidedQLipschitz_def (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    IsCoupledLocalOneSidedQLipschitz Q f g_star t y = Matrix.IsLocalOneSidedQLipschitz Q
      (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp := rfl

/-- Global $Q$-logarithmic Lipschitz constant `L_Q[t, f, g_*]` of `x ↦ f(t, x, g_*(t, x))`. -/
noncomputable def coupledGlobalQLogLip (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) : ℝ :=
  Matrix.qLogLipschitzConst Q
    (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp)
theorem coupledGlobalQLogLip_def (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) :
    coupledGlobalQLogLip Q f g_star t = Matrix.qLogLipschitzConst Q
      (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) := rfl

/-- Domain-restricted local $Q$-logarithmic Lipschitz constant `L_Q^Ω[t, f, g_*](y)`. -/
noncomputable def coupledLocalQLogLipOn (Q : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.localQLogLipschitzOn Q (WithLp.ofLp '' Ω)
    (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp
theorem coupledLocalQLogLipOn_def (Q : Matrix ι ι ℝ) (Ω : Set (EuclideanSpace ℝ ι))
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    coupledLocalQLogLipOn Q Ω f g_star t y = Matrix.localQLogLipschitzOn Q (WithLp.ofLp '' Ω)
      (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp := rfl

/-- Whole-space local $Q$-logarithmic Lipschitz constant `L_Q[t, f, g_*](y)` anchored at `y`. -/
noncomputable def coupledLocalQLogLip (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.localQLogLipschitz Q
    (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp
theorem coupledLocalQLogLip_def (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    coupledLocalQLogLip Q f g_star t y = Matrix.localQLogLipschitz Q
      (fun x : ι → ℝ ↦ (f t (WithLp.toLp 2 x) (g_star t (WithLp.toLp 2 x))).ofLp) y.ofLp := rfl

@[simp, grind =] theorem coupledLocalQLogLipOn_univ (Q : Matrix ι ι ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι)
    (g_star : ℝ → EuclideanSpace ℝ ι → G) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    coupledLocalQLogLipOn Q Set.univ f g_star t y = coupledLocalQLogLip Q f g_star t y := by
  rw [coupledLocalQLogLipOn_def, image_ofLp_univ, Matrix.localQLogLipschitzOn_univ,
    ← coupledLocalQLogLip_def]

section CoupledLogLipAPI

variable {Q : Matrix ι ι ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
  {f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι}
  {g_star : ℝ → EuclideanSpace ℝ ι → G} {t : ℝ} {y : EuclideanSpace ℝ ι}

@[simp, grind =] theorem isCoupledQLipschitz_iff :
    IsCoupledQLipschitz Q f g_star t ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ ι,
      euclidQNorm Q (f t x (g_star t x) - f t y (g_star t y)) ≤ L * euclidQNorm Q (x - y) := by
  rw [isCoupledQLipschitz_def, Matrix.isQLipschitz_iff]; refine exists_congr fun L ↦ ?_
  rw [Matrix.isQLipschitzWith_iff]; refine and_congr_right fun _ ↦ ⟨fun h x z ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [euclidQNorm_def, WithLp.ofLp_sub, WithLp.toLp_ofLp] using h x.ofLp z.ofLp
  · simpa only [euclidQNorm_def, WithLp.ofLp_sub, WithLp.ofLp_toLp] using
      h (WithLp.toLp 2 u) (WithLp.toLp 2 v)

@[simp, grind =] theorem isCoupledLocalOneSidedQLipschitzOn_iff :
    IsCoupledLocalOneSidedQLipschitzOn Q Ω f g_star t y ↔ ∃ M : ℝ, ∀ x ∈ Ω,
      euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) ≤
        M * euclidQNormSq Q (x - y) := by
  rw [isCoupledLocalOneSidedQLipschitzOn_def, Matrix.isLocalOneSidedQLipschitzOn_iff]
  refine exists_congr fun M ↦ ⟨fun h x hx ↦ ?_, fun h u ⟨x, hx, hux⟩ ↦ ?_⟩
  · simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_sub, WithLp.toLp_ofLp] using
      h x.ofLp ⟨x, hx, rfl⟩
  · subst hux
    simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_sub, WithLp.toLp_ofLp] using
      h x hx

@[simp, grind =] theorem isCoupledLocalOneSidedQLipschitz_iff :
    IsCoupledLocalOneSidedQLipschitz Q f g_star t y ↔ ∃ M : ℝ, ∀ x : EuclideanSpace ℝ ι,
      euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) ≤
        M * euclidQNormSq Q (x - y) := by
  rw [isCoupledLocalOneSidedQLipschitz_def, Matrix.isLocalOneSidedQLipschitz_iff]
  refine exists_congr fun M ↦ ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_sub, WithLp.toLp_ofLp] using
      h x.ofLp
  · simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      WithLp.toLp_ofLp] using h (WithLp.toLp 2 u)

/-- Every whole-space witness `IsCoupledLocalOneSidedQLipschitz` restricts to any subset `Ω`. -/
theorem IsCoupledLocalOneSidedQLipschitz.isCoupledLocalOneSidedQLipschitzOn
    (h : IsCoupledLocalOneSidedQLipschitz Q f g_star t y) (Ω : Set (EuclideanSpace ℝ ι)) :
    IsCoupledLocalOneSidedQLipschitzOn Q Ω f g_star t y :=
  h.isLocalOneSidedQLipschitzOn (WithLp.ofLp '' Ω)

/-- Every globally $Q$-Lipschitz coupled vector field is locally one-sided $Q$-Lipschitz at `y`. -/
theorem IsCoupledQLipschitz.isCoupledLocalOneSidedQLipschitz (hQ : Q.PosDef)
    (hf : IsCoupledQLipschitz Q f g_star t) (y : EuclideanSpace ℝ ι) :
    IsCoupledLocalOneSidedQLipschitz Q f g_star t y :=
  hf.isLocalOneSidedQLipschitz hQ y.ofLp

/-- Domain-guarded local one-sided $Q$-Lipschitz inequality on `Ω` for `coupledLocalQLogLipOn`. -/
theorem euclidQInner_sub_le_coupledLocalQLogLipOn (hQ : Q.PosDef)
    (hloc : IsCoupledLocalOneSidedQLipschitzOn Q Ω f g_star t y) :
    ∀ x ∈ Ω, euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) ≤
      coupledLocalQLogLipOn Q Ω f g_star t y * euclidQNormSq Q (x - y) := fun x hx ↦ by
  simpa only [euclidQInner_def, euclidQNormSq_def, coupledLocalQLogLipOn_def, WithLp.ofLp_sub,
    WithLp.toLp_ofLp] using hloc.qInner_sub_le_localQLogLipschitzOn hQ x.ofLp ⟨x, hx, rfl⟩

/-- Domain-guarded whole-space local one-sided $Q$-Lipschitz inequality for
`coupledLocalQLogLip`. -/
theorem euclidQInner_sub_le_coupledLocalQLogLip (hQ : Q.PosDef)
    (hloc : IsCoupledLocalOneSidedQLipschitz Q f g_star t y) (x : EuclideanSpace ℝ ι) :
    euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) ≤
      coupledLocalQLogLip Q f g_star t y * euclidQNormSq Q (x - y) := by
  simpa only [euclidQInner_def, euclidQNormSq_def, coupledLocalQLogLip_def, WithLp.ofLp_sub,
    WithLp.toLp_ofLp] using hloc.qInner_sub_le_localQLogLipschitz hQ x.ofLp

/-- Comparison bound `coupledLocalQLogLip Q f g_star t y ≤ coupledGlobalQLogLip Q f g_star t`
whenever `[Nonempty ι]`, `Q.PosDef`, and `IsCoupledQLipschitz Q f g_star t`. -/
theorem coupledLocalQLogLip_le_coupledGlobalQLogLip [Nonempty ι] (hQ : Q.PosDef)
    (hlip : IsCoupledQLipschitz Q f g_star t) (y : EuclideanSpace ℝ ι) :
    coupledLocalQLogLip Q f g_star t y ≤ coupledGlobalQLogLip Q f g_star t :=
  Matrix.localQLogLipschitz_le_qLogLipschitzConst hQ hlip y.ofLp

/-- Domain monotonicity of `coupledLocalQLogLipOn` up to `coupledLocalQLogLip` when `Ω` contains a
point distinct from `y`. -/
theorem coupledLocalQLogLipOn_le_coupledLocalQLogLip (hQ : Q.PosDef)
    (hex : ∃ x ∈ Ω, x ≠ y) (hloc : IsCoupledLocalOneSidedQLipschitz Q f g_star t y) :
    coupledLocalQLogLipOn Q Ω f g_star t y ≤ coupledLocalQLogLip Q f g_star t y := by
  obtain ⟨x, hx, hxy⟩ := hex
  exact Matrix.localQLogLipschitzOn_le_localQLogLipschitz hQ
    ⟨x.ofLp, ⟨x, hx, rfl⟩, fun h ↦ hxy (WithLp.ofLp_injective 2 h)⟩ hloc

end CoupledLogLipAPI
end CoupledQLogLipschitz

/-! ### 3. Classical and Carathéodory differential comparison lemmas -/

section ComparisonLemma

/-- Classical signed $L^1$ differential comparison inequality on `[t₀, t_f]` under closed-interval
differentiability `DifferentiableOn ℝ e (Icc t₀ t_f)`. -/
theorem le_integral_exp_add_of_differentiableOn_Icc {e α β : ℝ → ℝ} {t₀ t_f : ℝ}
    (he : DifferentiableOn ℝ e (Icc t₀ t_f)) (hα : IntegrableOn α (Icc t₀ t_f))
    (hβ : IntegrableOn β (Icc t₀ t_f)) (hle : ∀ t ∈ Ioo t₀ t_f, deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc t₀ t_f, e t ≤ (∫ s in t₀..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in t₀..t, β τ) * e t₀ := fun t ht ↦ by
  linarith [ODE.le_add_integral_exp_of_differentiableOn_Icc he hα hβ hle t ht]

/-- Classical signed $L^1$ differential comparison inequality on `[0, T]` under closed-interval
differentiability `DifferentiableOn ℝ e (Icc 0 T)` and integrable weights `α, β` on `[0, T]`. -/
theorem le_integral_exp_add_of_differentiableOn_Icc_zero {e α β : ℝ → ℝ} {T : ℝ}
    (he : DifferentiableOn ℝ e (Icc 0 T)) (hα : IntegrableOn α (Icc 0 T))
    (hβ : IntegrableOn β (Icc 0 T)) (hle : ∀ t ∈ Ioo 0 T, deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc 0 T, e t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * e 0 :=
  le_integral_exp_add_of_differentiableOn_Icc he hα hβ hle

/-- Carathéodory signed $L^1$ differential comparison inequality on `[t₀, t_f]` under
`AbsolutelyContinuousOnInterval e t₀ t_f` and `deriv e t ≤ β t * e t + α t` a.e. on `Ioo t₀ t_f`. -/
theorem le_integral_exp_add_of_absolutelyContinuousOnInterval {e α β : ℝ → ℝ} {t₀ t_f : ℝ}
    (he : AbsolutelyContinuousOnInterval e t₀ t_f) (hα : IntegrableOn α (Icc t₀ t_f))
    (hβ : IntegrableOn β (Icc t₀ t_f))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc t₀ t_f, e t ≤ (∫ s in t₀..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in t₀..t, β τ) * e t₀ := fun t ht ↦ by
  linarith [ODE.le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le he hα hβ hle t ht]

end ComparisonLemma

/-! ### 4. Repaired Grönwall-type ODE trajectory perturbation bounds -/

section TrajectoryPerturbationCore

variable {ι κ : Type*} [Fintype ι]

/-- Every Carathéodory solution `x` on `[t₀, t_f]` belongs to `L^\infty(Ioo t₀ t_f)` (with finite
essential supremum seminorm) by continuity on the compact interval `Icc t₀ t_f`. -/
theorem memLp_top_of_isComponentODESolOn {t₀ t_f : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : ℝ → EuclideanSpace ℝ ι}
    (hx : IsComponentODESolOn t₀ t_f x₀ f g x) : MemLp x ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  refine memLp_top_of_bound
    ((hx.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t (Ioo_subset_Icc_self ht)

/-- Every Carathéodory solution `x` on `[t₀, t_f]` takes values a.e. on `Ioo t₀ t_f` in the closed
Euclidean ball of radius `(eLpNorm x ⊤ (volume.restrict (Ioo t₀ t_f))).toReal`. -/
theorem ae_mem_closedBall_eLpNorm_of_isComponentODESolOn {t₀ t_f : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : ℝ → EuclideanSpace ℝ ι}
    (hx : IsComponentODESolOn t₀ t_f x₀ f g x) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      x t ∈ Metric.closedBall 0 (eLpNorm x ⊤ (volume.restrict (Ioo t₀ t_f))).toReal := by
  have hlp := memLp_top_of_isComponentODESolOn hx
  have htop : eLpNorm x ⊤ (volume.restrict (Ioo t₀ t_f)) ≠ ⊤ := hlp.eLpNorm_lt_top.ne
  rw [eLpNorm_exponent_top hlp.aestronglyMeasurable] at htop ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := x) (μ := volume.restrict (Ioo t₀ t_f))] with t ht
  rw [mem_closedBall_zero_iff]; simpa only [toReal_eNorm] using ENNReal.toReal_mono htop ht

private lemma ac_ofLp {a b : ℝ} {x : ℝ → EuclideanSpace ℝ ι}
    (hx : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (x t).ofLp) a b :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i; rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (u - v) i
    ).comp_absolutelyContinuousOnInterval hx

private lemma euclidQNorm_sub_le_core {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {t₀ t_f L : ℝ}
    (hL : 0 ≤ L) {Ω_state Ω : Set (EuclideanSpace ℝ ι)} {Ω_g : Set (EuclideanSpace ℝ κ)}
    {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {x_hat x_star : ℝ → EuclideanSpace ℝ ι} {eps : ℝ → EuclideanSpace ℝ ι → ℝ}
    {normG : EuclideanSpace ℝ κ → ℝ} (hnormG_neg : ∀ v, normG (-v) = normG v)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hx_star_mem : ∀ t ∈ Icc t₀ t_f, x_star t ∈ Ω_state)
    (hg_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      g_hat t (x_hat t) ∈ Ω_g ∧ g_star t (x_hat t) ∈ Ω_g)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ ∈ Ω_g, ∀ y₂ ∈ Ω_g, euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * normG (y₁ - y₂))
    (hg_err : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x ∈ Ω, normG (g_hat t x - g_star t x) ≤ eps t x)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitzOn Q Ω_state f g_star t (x_hat t))
    (hlog_int : IntegrableOn
      (fun t ↦ coupledLocalQLogLipOn Q Ω_state f g_star t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLipOn Q Ω_state f g_star τ (x_hat τ)) := by
  let F_star : ℝ → (ι → ℝ) → (ι → ℝ) :=
    fun s x ↦ (f s (WithLp.toLp 2 x) (g_star s (WithLp.toLp 2 x))).ofLp
  let F_hat : ℝ → (ι → ℝ) → (ι → ℝ) :=
    fun s x ↦ (f s (WithLp.toLp 2 x) (g_hat s (WithLp.toLp 2 x))).ofLp
  have hinit : (x_hat t₀).ofLp = (x_star t₀).ofLp :=
    congrArg WithLp.ofLp (hx_hat.initial.trans hx_star.initial.symm)
  have hx_star_d : ∀ᵐ t ∂volume.restrict (Icc t₀ t_f),
      HasDerivAt (fun s ↦ (x_star s).ofLp) (F_star t (x_star t).ofLp) t :=
    hx_star.ae_hasDerivAt_Icc.mono fun t hd ↦ hasDerivAt_pi.mpr fun i ↦ by
      dsimp only [F_star, WithLp.toLp_ofLp]
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd
  have hx_hat_d : ∀ᵐ t ∂volume.restrict (Icc t₀ t_f),
      HasDerivAt (fun s ↦ (x_hat s).ofLp) (F_hat t (x_hat t).ofLp) t :=
    hx_hat.ae_hasDerivAt_Icc.mono fun t hd ↦ hasDerivAt_pi.mpr fun i ↦ by
      dsimp only [F_hat, WithLp.toLp_ofLp]
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd
  have hF_loc : ∀ᵐ t ∂volume.restrict (Icc t₀ t_f),
      Matrix.IsLocalOneSidedQLipschitzOn Q (WithLp.ofLp '' Ω_state) (F_star t)
        (x_hat t).ofLp := by rw [← restrict_Ioo_eq_restrict_Icc]; exact hloc
  have hβ_int : IntegrableOn
      (fun t ↦ Matrix.localQLogLipschitzOn Q (WithLp.ofLp '' Ω_state) (F_star t) (x_hat t).ofLp)
      (Icc t₀ t_f) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hα_int : IntegrableOn (fun t ↦ L * eps t (x_hat t)) (Icc t₀ t_f) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact heps_int.const_mul L
  have hres : ∀ᵐ t ∂volume.restrict (Icc t₀ t_f),
      Matrix.qNorm Q (F_star t (x_hat t).ofLp - F_hat t (x_hat t).ofLp) ≤ L * eps t (x_hat t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mem_closedBall_eLpNorm_of_isComponentODESolOn hx_hat, hg_mem, hf_lip, hg_err] with
      t ht hball hgm hfl hge
    have h1 := hfl (x_hat t) hball _ hgm.2 _ hgm.1
    rw [show g_star t (x_hat t) - g_hat t (x_hat t) =
        -(g_hat t (x_hat t) - g_star t (x_hat t)) by abel, hnormG_neg] at h1
    have h2 : L * normG (g_hat t (x_hat t) - g_star t (x_hat t)) ≤ L * eps t (x_hat t) :=
      mul_le_mul_of_nonneg_left (hge (x_hat t) (hx_hat_mem t (Ioo_subset_Icc_self ht))) hL
    simpa only [F_star, F_hat, WithLp.toLp_ofLp, ← WithLp.ofLp_sub, ← euclidQNorm_def] using
      h1.trans h2
  intro t ht
  simpa only [euclidQNorm_def, WithLp.ofLp_sub, mul_assoc, intervalIntegral.integral_const_mul,
    coupledLocalQLogLipOn_def] using
    Matrix.qNorm_sub_le_integral_exp_of_localQLogLipschitzOn (Ω := WithLp.ofLp '' Ω_state)
      hQ hx_hat.le hinit (ac_ofLp hx_hat.absolutelyContinuousOnInterval)
      (ac_ofLp hx_star.absolutelyContinuousOnInterval) hx_star_d hx_hat_d
      (fun s hs ↦ ⟨x_star s, hx_star_mem s hs, rfl⟩) hF_loc hβ_int hα_int hres t ht

end TrajectoryPerturbationCore

section TrajectoryPerturbationTheorems

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} {t₀ t_f L : ℝ}
  {Ω : Set (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {x_hat x_star : ℝ → EuclideanSpace ℝ ι} {eps : ℝ → EuclideanSpace ℝ ι → ℝ}

/-- **Unbundled domain-restricted Grönwall trajectory error bound** on `[t₀, t_f]` for general
(possibly unbounded) component functions `g_hat, g_star` when `x_star` stays in `Ω_state` and
`g_hat, g_star` along `x_hat` lie in `Ω_g`. -/
theorem euclidQNorm_sub_le_of_coupledLocalQLogLipOn
    {Ω_state : Set (EuclideanSpace ℝ ι)} {Ω_g : Set (EuclideanSpace ℝ κ)}
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hx_star_mem : ∀ t ∈ Icc t₀ t_f, x_star t ∈ Ω_state)
    (hg_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      g_hat t (x_hat t) ∈ Ω_g ∧ g_star t (x_hat t) ∈ Ω_g)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ ∈ Ω_g, ∀ y₂ ∈ Ω_g, euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * ‖y₁ - y₂‖)
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitzOn Q Ω_state f g_star t (x_hat t))
    (hlog_int : IntegrableOn
      (fun t ↦ coupledLocalQLogLipOn Q Ω_state f g_star t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLipOn Q Ω_state f g_star τ (x_hat τ)) :=
  euclidQNorm_sub_le_core hQ hL norm_neg hx_hat hx_star hx_hat_mem hx_star_mem hg_mem hf_lip
    hg_err hloc hlog_int heps_int

/-- **Unbundled whole-space Grönwall trajectory error bound** on `[t₀, t_f]` for general (possibly
unbounded) component functions `g_hat, g_star`. -/
theorem euclidQNorm_sub_le_of_hasNormModelErrorBound
    {g_hat g_star : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ y₂ : EuclideanSpace ℝ κ, euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * ‖y₁ - y₂‖)
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat g_star eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitz Q f g_star t (x_hat t))
    (hlog_int : IntegrableOn (fun t ↦ coupledLocalQLogLip Q f g_star t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star τ (x_hat τ)) := by
  simpa only [coupledLocalQLogLipOn_univ] using
    euclidQNorm_sub_le_of_coupledLocalQLogLipOn (Ω_state := Set.univ) (Ω_g := Set.univ) hQ hL
      hx_hat hx_star hx_hat_mem (fun _ _ ↦ mem_univ _)
      (Eventually.of_forall fun _ ↦ ⟨mem_univ _, mem_univ _⟩)
      (hf_lip.mono fun _ ht x hx y₁ _ y₂ _ ↦ ht x hx y₁ y₂) hg_err
      (hloc.mono fun _ ht ↦ ht.isCoupledLocalOneSidedQLipschitzOn Set.univ)
      (by simpa only [coupledLocalQLogLipOn_univ] using hlog_int) heps_int

private lemma ae_mem_closedBall_add_norm_componentSpace
    (g_hat g_star : ComponentSpace t₀ t_f ι κ 0) (x : ℝ → EuclideanSpace ℝ ι) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      g_hat.rep t (x t) ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖) ∧
        g_star.rep t (x t) ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖) := by
  filter_upwards [CaratheodoryCk.ae_norm_rep_le g_hat, CaratheodoryCk.ae_norm_rep_le g_star] with
    t hhat hstar
  exact ⟨mem_closedBall_zero_iff.mpr ((hhat (x t)).trans (le_add_of_nonneg_right (norm_nonneg _))),
    mem_closedBall_zero_iff.mpr ((hstar (x t)).trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

/-- **Repaired Grönwall-type trajectory perturbation bound on `ComponentSpace` (Euclidean component
norm)** across `Icc t₀ t_f`, integrating from the initial time `t₀`. -/
theorem euclidQNorm_sub_le_of_componentSpace {g_hat g_star : ComponentSpace t₀ t_f ι κ 0}
    (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat.rep x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star.rep x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      ∀ y₂ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * ‖y₁ - y₂‖)
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitz Q f g_star.rep t (x_hat t))
    (hlog_int : IntegrableOn (fun t ↦ coupledLocalQLogLip Q f g_star.rep t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star.rep τ (x_hat τ)) := by
  simpa only [coupledLocalQLogLipOn_univ] using
    euclidQNorm_sub_le_of_coupledLocalQLogLipOn (Ω_state := Set.univ) hQ hL hx_hat hx_star
      hx_hat_mem (fun _ _ ↦ mem_univ _)
      (ae_mem_closedBall_add_norm_componentSpace g_hat g_star x_hat) hf_lip hg_err
      (hloc.mono fun _ ht ↦ ht.isCoupledLocalOneSidedQLipschitzOn Set.univ)
      (by simpa only [coupledLocalQLogLipOn_univ] using hlog_int) heps_int

/-- **Repaired Grönwall-type trajectory perturbation bound on `ComponentSpace` (weighted `Q_G`
component norm)** across `Icc t₀ t_f`. -/
theorem euclidQNorm_sub_le_of_componentSpace_qNorm {Q_G : Matrix κ κ ℝ}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 0} (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat.rep x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star.rep x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      ∀ y₂ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * euclidQNorm Q_G (y₁ - y₂))
    (hg_err : HasQNormModelErrorBound Q_G t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitz Q f g_star.rep t (x_hat t))
    (hlog_int : IntegrableOn (fun t ↦ coupledLocalQLogLip Q f g_star.rep t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star.rep τ (x_hat τ)) := by
  simpa only [coupledLocalQLogLipOn_univ] using
    euclidQNorm_sub_le_core (Ω_state := Set.univ) hQ hL (euclidQNorm_neg Q_G) hx_hat hx_star
      hx_hat_mem (fun _ _ ↦ mem_univ _)
      (ae_mem_closedBall_add_norm_componentSpace g_hat g_star x_hat) hf_lip hg_err
      (hloc.mono fun _ ht ↦ ht.isCoupledLocalOneSidedQLipschitzOn Set.univ)
      (by simpa only [coupledLocalQLogLipOn_univ] using hlog_int) heps_int

/-- `[0, T]` specialization (`t₀ = 0`) of `euclidQNorm_sub_le_of_componentSpace` across
`Icc 0 T`. -/
theorem euclidQNorm_sub_le_of_componentSpace_zero {T : ℝ}
    {g_hat g_star : ComponentSpace 0 T ι κ 0} (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn 0 T x₀ f g_hat.rep x_hat)
    (hx_star : IsComponentODESolOn 0 T x₀ f g_star.rep x_star)
    (hx_hat_mem : ∀ t ∈ Icc 0 T, x_hat t ∈ Ω)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo 0 T))).toReal,
      ∀ y₁ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      ∀ y₂ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * ‖y₁ - y₂‖)
    (hg_err : HasNormModelErrorBound 0 T Ω g_hat.rep g_star.rep eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      IsCoupledLocalOneSidedQLipschitz Q f g_star.rep t (x_hat t))
    (hlog_int : IntegrableOn (fun t ↦ coupledLocalQLogLip Q f g_star.rep t (x_hat t)) (Ioo 0 T))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo 0 T)) :
    ∀ t ∈ Icc 0 T, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in (0 : ℝ)..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star.rep τ (x_hat τ)) :=
  euclidQNorm_sub_le_of_componentSpace hQ hL hx_hat hx_star hx_hat_mem hf_lip hg_err hloc
    hlog_int heps_int

end TrajectoryPerturbationTheorems

section SameDimensionPerturbation

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} {t₀ t_f L : ℝ}
  {Ω : Set (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {g_hat g_star : ComponentSpace t₀ t_f ι ι 0}
  {x_hat x_star : ℝ → EuclideanSpace ℝ ι} {eps : ℝ → EuclideanSpace ℝ ι → ℝ}

/-- Same-dimension (`κ = ι`) specialization of `euclidQNorm_sub_le_of_componentSpace_qNorm` where
both state and component perturbations are measured in `euclidQNorm Q`. -/
theorem euclidQNorm_sub_le_of_componentSpace_sameDim (hQ : Q.PosDef) (hL : 0 ≤ L)
    (hx_hat : IsComponentODESolOn t₀ t_f x₀ f g_hat.rep x_hat)
    (hx_star : IsComponentODESolOn t₀ t_f x₀ f g_star.rep x_star)
    (hx_hat_mem : ∀ t ∈ Icc t₀ t_f, x_hat t ∈ Ω)
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ∀ x ∈ Metric.closedBall 0 (eLpNorm x_hat ⊤ (volume.restrict (Ioo t₀ t_f))).toReal,
      ∀ y₁ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      ∀ y₂ ∈ Metric.closedBall 0 (‖g_hat‖ + ‖g_star‖),
      euclidQNorm Q (f t x y₁ - f t x y₂) ≤ L * euclidQNorm Q (y₁ - y₂))
    (hg_err : HasQNormModelErrorBound Q t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hloc : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      IsCoupledLocalOneSidedQLipschitz Q f g_star.rep t (x_hat t))
    (hlog_int : IntegrableOn (fun t ↦ coupledLocalQLogLip Q f g_star.rep t (x_hat t)) (Ioo t₀ t_f))
    (heps_int : IntegrableOn (fun t ↦ eps t (x_hat t)) (Ioo t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, euclidQNorm Q (x_hat t - x_star t) ≤
      L * ∫ s in t₀..t, eps s (x_hat s) *
        Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star.rep τ (x_hat τ)) :=
  euclidQNorm_sub_le_of_componentSpace_qNorm hQ hL hx_hat hx_star hx_hat_mem hf_lip hg_err hloc
    hlog_int heps_int

end SameDimensionPerturbation

/-! ### 5. Linearized matrix logarithmic norm and Cholesky spectral formula -/

section LinearizedLogNorm

section GeneralIndex

variable {ι G : Type*} [Fintype ι]

/-- Linearized approximation `\widetilde{L}_Q` to the local $Q$-logarithmic Lipschitz constant,
given by the weighted matrix $Q$-logarithmic norm `Matrix.matrixQLogNorm Q A_star`. -/
noncomputable def approxLocalQLogLip (Q A_star : Matrix ι ι ℝ) : ℝ := Matrix.matrixQLogNorm Q A_star
theorem approxLocalQLogLip_def (Q A_star : Matrix ι ι ℝ) :
    approxLocalQLogLip Q A_star = Matrix.matrixQLogNorm Q A_star := rfl

/-- Euclidean Rayleigh-quotient supremum formula for `approxLocalQLogLip Q A_star`. -/
theorem approxLocalQLogLip_eq_sSup (Q A_star : Matrix ι ι ℝ) :
    approxLocalQLogLip Q A_star =
      sSup {c : ℝ | ∃ v : EuclideanSpace ℝ ι, v ≠ 0 ∧
        c = euclidQInner Q v (WithLp.toLp 2 (A_star.mulVec v.ofLp)) / euclidQNormSq Q v} := by
  rw [approxLocalQLogLip_def, Matrix.matrixQLogNorm_def]; congr 1; ext c
  exact ⟨fun ⟨u, hu, hc⟩ ↦ ⟨WithLp.toLp 2 u, fun h ↦ hu (by simpa using congrArg WithLp.ofLp h),
      by simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_toLp] using hc⟩,
    fun ⟨v, hv, hc⟩ ↦ ⟨v.ofLp, fun h ↦ hv (WithLp.ofLp_injective 2 h),
      by simpa only [euclidQInner_def, euclidQNormSq_def, WithLp.ofLp_toLp] using hc⟩⟩

/-- Pointwise quadratic bound `euclidQInner Q v (A_star v) ≤ approxLocalQLogLip Q A_star * ‖v‖_Q^2`
for positive-definite `Q`. -/
theorem euclidQInner_mulVec_le_approxLocalQLogLip {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (A_star : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    euclidQInner Q v (WithLp.toLp 2 (A_star.mulVec v.ofLp)) ≤
      approxLocalQLogLip Q A_star * euclidQNormSq Q v := by
  simpa only [euclidQInner_def, euclidQNormSq_def, approxLocalQLogLip_def, WithLp.ofLp_toLp] using
    Matrix.qInner_mulVec_le_matrixQLogNorm hQ A_star v.ofLp

/-- **Quantitative $O(\|x - y\|_Q)$ Taylor difference-quotient bound** between the nonlinear and
linearized one-sided $Q$-Rayleigh quotients for `x ≠ y` under `Q.PosDef`. -/
theorem abs_euclidQInner_div_sub_le {Q A_star : Matrix ι ι ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι}
    {g_star : ℝ → EuclideanSpace ℝ ι → G} {t K : ℝ} {x y : EuclideanSpace ℝ ι}
    (hQ : Q.PosDef) (hxy : x ≠ y)
    (htaylor : euclidQNorm Q
        (f t x (g_star t x) - f t y (g_star t y) - WithLp.toLp 2 (A_star.mulVec (x - y).ofLp)) ≤
      K * euclidQNorm Q (x - y) ^ 2) :
    |euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) / euclidQNormSq Q (x - y) -
        euclidQInner Q (x - y) (WithLp.toLp 2 (A_star.mulVec (x - y).ofLp)) /
          euclidQNormSq Q (x - y)| ≤ K * euclidQNorm Q (x - y) := by
  have hne : x.ofLp ≠ y.ofLp := fun h ↦ hxy (WithLp.ofLp_injective 2 h)
  simpa only [euclidQInner_def, euclidQNormSq_def, euclidQNorm_def, WithLp.ofLp_sub,
    WithLp.toLp_ofLp, WithLp.ofLp_toLp] using
    Matrix.abs_qInner_sub_div_qNormSq_sub_le hQ
      (F := fun u ↦ (f t (WithLp.toLp 2 u) (g_star t (WithLp.toLp 2 u))).ofLp) hne
      (by simpa only [euclidQNorm_def, WithLp.ofLp_sub, WithLp.toLp_ofLp,
        WithLp.ofLp_toLp] using htaylor)

/-- **Domain-localized upper bound on `coupledLocalQLogLipOn` via `approxLocalQLogLip`** on any
subset `Ω` within $Q$-radius `R` of `y` containing a point `x ≠ y`. -/
theorem coupledLocalQLogLipOn_le_approxLocalQLogLip_add_mul {Q A_star : Matrix ι ι ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} {f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι}
    {g_star : ℝ → EuclideanSpace ℝ ι → G} {t K R : ℝ} {y : EuclideanSpace ℝ ι}
    (hQ : Q.PosDef) (hex : ∃ x ∈ Ω, x ≠ y)
    (htaylor : ∀ x ∈ Ω, euclidQNorm Q
        (f t x (g_star t x) - f t y (g_star t y) - WithLp.toLp 2 (A_star.mulVec (x - y).ofLp)) ≤
      K * euclidQNorm Q (x - y) ^ 2)
    (hR : ∀ x ∈ Ω, euclidQNorm Q (x - y) ≤ R) :
    coupledLocalQLogLipOn Q Ω f g_star t y ≤ approxLocalQLogLip Q A_star + K * R := by
  obtain ⟨x₀, hx₀, hne₀⟩ := hex
  refine Matrix.localQLogLipschitzOn_le_matrixQLogNorm_add_mul hQ
    ⟨x₀.ofLp, ⟨x₀, hx₀, rfl⟩, fun h ↦ hne₀ (WithLp.ofLp_injective 2 h)⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [euclidQNorm_def, WithLp.ofLp_sub, WithLp.toLp_ofLp, WithLp.ofLp_toLp] using
      htaylor x hx
  · rintro _ ⟨x, hx, rfl⟩; simpa only [euclidQNorm_def, WithLp.ofLp_sub] using hR x hx

end GeneralIndex

section CholeskySpectrumAndChainRule

/-- **Symmetric congruence eigenvalue formula for `approxLocalQLogLip`** under `IsUnit C.det` and
`Q = C * Cᵀ`. -/
theorem approxLocalQLogLip_eq_sup'_eigenvalues_symmCongrPart {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {Q A_star C : Matrix ι ι ℝ}
    (hC : IsUnit C.det) (hQ : Q = C * Cᵀ) :
    approxLocalQLogLip Q A_star =
      Finset.univ.sup' Finset.univ_nonempty
        (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_symmCongrPart C A_star)) :=
  Matrix.matrixQLogNorm_eq_sup'_eigenvalues_symmCongrPart hC hQ

/-- **Canonical Cholesky spectral formula for `approxLocalQLogLip`** on any nonempty finite linear
order with `hQ : Q.PosDef`, using the lower-triangular Cholesky factor `C = hQ.choleskyUpperᵀ`. -/
theorem approxLocalQLogLip_eq_sup'_eigenvalues_cholesky {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (A_star : Matrix ι ι ℝ) :
    IsUnit (hQ.choleskyUpperᵀ).det ∧ Q = hQ.choleskyUpperᵀ * (hQ.choleskyUpperᵀ)ᵀ ∧
      approxLocalQLogLip Q A_star =
        Finset.univ.sup' Finset.univ_nonempty
          (Matrix.IsHermitian.eigenvalues
            (Matrix.isHermitian_symmCongrPart hQ.choleskyUpperᵀ A_star)) := by
  have hQ_eq : Q = hQ.choleskyUpperᵀ * (hQ.choleskyUpperᵀ)ᵀ := by
    rw [Matrix.transpose_transpose]; exact hQ.transpose_choleskyUpper_mul_self.symm
  have hdet : IsUnit (hQ.choleskyUpperᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (hQ.isUnit_of_eq_transpose_mul_self hQ.transpose_choleskyUpper_mul_self.symm)
  exact ⟨hdet, hQ_eq, approxLocalQLogLip_eq_sup'_eigenvalues_symmCongrPart hdet hQ_eq⟩

/-- Coupled total Fréchet derivative chain-rule identity at `(t, y)` for
`x ↦ f t x (g_star t x)`. -/
theorem hasFDerivAt_coupled {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → G → F} {g_star : ℝ → E → G}
    {t : ℝ} {y : E} {df : E × G →L[ℝ] F} {dg : E →L[ℝ] G}
    (hf : HasFDerivAt (Function.uncurry (f t)) df (y, g_star t y))
    (hg : HasFDerivAt (g_star t) dg y) :
    HasFDerivAt (fun x ↦ f t x (g_star t x))
      (df.comp (ContinuousLinearMap.inl ℝ E G) +
        (df.comp (ContinuousLinearMap.inr ℝ E G)).comp dg) y := by
  refine (hf.comp y ((hasFDerivAt_id y).prodMk hg)).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]

private lemma euclidQNorm_le_sqrt_l2OpNorm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) : euclidQNorm M w ≤ Real.sqrt ‖M‖ * ‖w‖ := by
  rw [euclidQNorm_eq_weightedNorm, Matrix.weightedNorm_def, ← Real.sqrt_sq (norm_nonneg w),
    ← Real.sqrt_mul (norm_nonneg M)]
  exact Real.sqrt_le_sqrt ((real_inner_le_norm w _).trans
    ((mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M w) (norm_nonneg w)).trans_eq
      (by ring)))

private lemma norm_le_sqrt_l2OpNorm_inv_mul_euclidQNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (w : EuclideanSpace ℝ ι) :
    ‖w‖ ≤ Real.sqrt ‖Q⁻¹‖ * euclidQNorm Q w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hdot : ‖w‖ ^ 2 = |dotProduct w.ofLp w.ofLp| := by
      have h1 : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [h1, abs_of_nonneg (h1 ▸ sq_nonneg ‖w‖)]
    have hduality : ‖w‖ ^ 2 ≤ euclidQNorm Q w * (Real.sqrt ‖Q⁻¹‖ * ‖w‖) := by
      rw [hdot]
      exact (Matrix.abs_dotProduct_le_qNorm_mul_qNorm_inv hQ w.ofLp w.ofLp).trans
        (mul_le_mul_of_nonneg_left (euclidQNorm_le_sqrt_l2OpNorm_mul Q⁻¹ w)
          (euclidQNorm_nonneg Q w))
    nlinarith

/-- **Smooth $C^{1,1}$ Fréchet difference-quotient bound in the $Q$-norm** on a convex domain `Ω`
with explicit constant `L_F * √‖Q‖ * ‖Q⁻¹‖`. -/
theorem abs_euclidQInner_div_sub_le_of_fderiv_lipschitz {ι G : Type*} [Fintype ι] [DecidableEq ι]
    {Q A_star : Matrix ι ι ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    {f : ℝ → EuclideanSpace ℝ ι → G → EuclideanSpace ℝ ι} {g_star : ℝ → EuclideanSpace ℝ ι → G}
    {t L_F : ℝ} {x y : EuclideanSpace ℝ ι} (hQ : Q.PosDef) (hΩ : Convex ℝ Ω) (hLF : 0 ≤ L_F)
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ (fun u ↦ f t u (g_star t u)) z)
    (hA : ∀ v : EuclideanSpace ℝ ι,
      fderiv ℝ (fun u ↦ f t u (g_star t u)) y v = WithLp.toLp 2 (A_star.mulVec v.ofLp))
    (hlip : ∀ z ∈ Ω,
      ‖fderiv ℝ (fun u ↦ f t u (g_star t u)) z - fderiv ℝ (fun u ↦ f t u (g_star t u)) y‖ ≤
        L_F * ‖z - y‖) :
    |euclidQInner Q (x - y) (f t x (g_star t x) - f t y (g_star t y)) / euclidQNormSq Q (x - y) -
        euclidQInner Q (x - y) (WithLp.toLp 2 (A_star.mulVec (x - y).ofLp)) /
          euclidQNormSq Q (x - y)| ≤
      (L_F * Real.sqrt ‖Q‖ * ‖Q⁻¹‖) * euclidQNorm Q (x - y) := by
  let F_t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun u ↦ f t u (g_star t u)
  have hseg : segment ℝ y x ⊆ Ω := hΩ.segment_subset hy hx
  have hbd : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ F_t z - fderiv ℝ F_t y‖ ≤ L_F * ‖x - y‖ := by
    intro z hz; have hz_mem := hseg hz; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz_eq : a • y + b • x - y = b • (x - y) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    calc ‖fderiv ℝ F_t (a • y + b • x) - fderiv ℝ F_t y‖
        ≤ L_F * ‖a • y + b • x - y‖ := hlip _ hz_mem
      _ = L_F * (b * ‖x - y‖) := by rw [hz_eq, norm_smul, Real.norm_of_nonneg hb]
      _ ≤ L_F * (1 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hLF
      _ = L_F * ‖x - y‖ := by ring
  have hrem_euc : ‖F_t x - F_t y - fderiv ℝ F_t y (x - y)‖ ≤ L_F * ‖x - y‖ ^ 2 := by
    simpa only [sq, mul_assoc] using (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz ↦ hdiff z (hseg hz)) hbd (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  refine abs_euclidQInner_div_sub_le hQ hxy ?_; rw [← hA (x - y)]
  calc euclidQNorm Q (F_t x - F_t y - fderiv ℝ F_t y (x - y))
      ≤ Real.sqrt ‖Q‖ * ‖F_t x - F_t y - fderiv ℝ F_t y (x - y)‖ :=
        euclidQNorm_le_sqrt_l2OpNorm_mul Q _
    _ ≤ Real.sqrt ‖Q‖ * (L_F * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hrem_euc (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ‖Q‖ * (L_F * (Real.sqrt ‖Q⁻¹‖ * euclidQNorm Q (x - y)) ^ 2) := by
        gcongr; exact norm_le_sqrt_l2OpNorm_inv_mul_euclidQNorm hQ (x - y)
    _ = (L_F * Real.sqrt ‖Q‖ * ‖Q⁻¹‖) * euclidQNorm Q (x - y) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg Q⁻¹)]; ring

end CholeskySpectrumAndChainRule
end LinearizedLogNorm

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` over
`(0, 1)` for `HasComponentwiseModelErrorBound`, `HasNormModelErrorBound`, and
`HasQNormModelErrorBound`. -/
theorem modelErrorBound_witness_fin_two :
    let g_star : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let g_hat : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![1, 2]
    let eps_vec : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![1, 2]
    let Q_G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    HasComponentwiseModelErrorBound 0 1 Set.univ g_hat g_star eps_vec ∧
      ¬ HasComponentwiseModelErrorBound 0 1 Set.univ g_hat g_star 0 ∧
      HasNormModelErrorBound 0 1 Set.univ g_hat g_star (fun _ _ ↦ Real.sqrt 5) ∧
      ¬ HasNormModelErrorBound 0 1 Set.univ g_hat g_star (fun _ _ ↦ 0) ∧
      HasQNormModelErrorBound Q_G 0 1 Set.univ g_hat g_star (fun _ _ ↦ Real.sqrt 17) ∧
      ¬ HasQNormModelErrorBound Q_G 0 1 Set.univ g_hat g_star (fun _ _ ↦ 0) := by
  dsimp only
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let Q_G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hne : (ae μ₀).NeBot := ae_neBot.mpr fun h0 ↦ by
    have hm : μ₀ univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
  have hv₀_norm : ‖v₀‖ = Real.sqrt 5 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [v₀]
  have hv₀_qnorm : euclidQNorm Q_G v₀ = Real.sqrt 17 := by
    rw [euclidQNorm_def, Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def]
    simp [v₀, Q_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨Eventually.of_forall fun _ _ _ j ↦ by fin_cases j <;> norm_num [v₀], fun h0 ↦ ?_,
    Eventually.of_forall fun _ _ _ ↦ by rw [sub_zero, hv₀_norm], fun h0 ↦ ?_,
    Eventually.of_forall fun _ _ _ ↦ by rw [sub_zero, hv₀_qnorm], fun h0 ↦ ?_⟩
  · have h := (hasComponentwiseModelErrorBound_iff.mp h0).exists.choose_spec 0 (mem_univ 0) 0
    norm_num [v₀] at h
  · have h := (hasNormModelErrorBound_iff.mp h0).exists.choose_spec 0 (mem_univ 0)
    rw [sub_zero, hv₀_norm] at h; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  · have h := (hasQNormModelErrorBound_iff.mp h0).exists.choose_spec 0 (mem_univ 0)
    rw [sub_zero, hv₀_qnorm] at h; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)]

/-- Concrete `[Nontrivial]` dissipative ODE witness on `EuclideanSpace ℝ (Fin 2)` over `(0, 1)`
verifying negative `coupledLocalQLogLip` and `approxLocalQLogLip`, non-tautology of
`IsCoupledLocalOneSidedQLipschitz`, and an active trajectory error bound. -/
theorem perturbation_bound_dissipative_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x y ↦ -x + y
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let g_star : ComponentSpace 0 1 (Fin 2) (Fin 2) 0 := 0
    let g_hat : ComponentSpace 0 1 (Fin 2) (Fin 2) 0 :=
      CaratheodoryCk.mkOfPre (fun _ _ ↦ v₀) (isPreCaratheodoryCk_const _ 0 v₀)
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - Real.exp (-t)) • v₀
    approxLocalQLogLip Q (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
      ¬ IsCoupledLocalOneSidedQLipschitz Q
        (fun _ (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 2)) ↦
          WithLp.toLp 2 ![x 0 ^ 3, 0]) (fun _ _ ↦ 0) 0 0 ∧
      IsComponentODESolOn 0 1 0 f g_hat.rep x_hat ∧
      IsComponentODESolOn 0 1 0 f g_star.rep x_star ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        coupledLocalQLogLip Q f g_star.rep t (x_hat t) = -1 ∧
          coupledLocalQLogLip Q f g_star.rep t (x_hat t) < 0) ∧
      0 < euclidQNorm Q (x_hat 1 - x_star 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, euclidQNorm Q (x_hat t - x_star t) ≤
        1 * ∫ s in (0 : ℝ)..t, (1 : ℝ) *
          Real.exp (∫ τ in s..t, coupledLocalQLogLip Q f g_star.rep τ (x_hat τ))) := by
  intro Q f v₀ g_star g_hat x_star x_hat
  have hv₀_norm : ‖v₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [v₀]
  have hneg_mv : (-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec = fun u ↦ -u := by
    ext u i; rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  have hlog_neg_id : ∀ y : Fin 2 → ℝ,
      Matrix.localQLogLipschitz Q (fun u : Fin 2 → ℝ ↦ -u) y = -1 := fun y ↦ by
    have h0 : Matrix.IsLocalOneSidedQLipschitz Q (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) y :=
      Matrix.isLocalOneSidedQLipschitz_iff.mpr ⟨0, fun _ ↦ by simp⟩
    have h0_val : Matrix.localQLogLipschitz Q (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) y = 0 := by
      simpa only [zero_smul, zero_mul] using
        Matrix.localQLogLipschitz_smul_of_nonneg Matrix.PosDef.one h0 (le_rfl : (0 : ℝ) ≤ 0)
    have hsh := Matrix.localQLogLipschitz_add_smul_id_add_const Matrix.PosDef.one h0 (-1) 0
    rw [h0_val, zero_add] at hsh; simpa only [zero_add, add_zero, neg_one_smul] using hsh
  have happrox : approxLocalQLogLip Q (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    rw [approxLocalQLogLip_def, Matrix.matrixQLogNorm_eq_localQLogLipschitz _ _ 0, hneg_mv]
    exact hlog_neg_id 0
  have hnot_cubic : ¬ IsCoupledLocalOneSidedQLipschitz Q
      (fun _ (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        WithLp.toLp 2 ![x 0 ^ 3, 0]) (fun _ _ ↦ 0) 0 0 := by
    rw [isCoupledLocalOneSidedQLipschitz_def, WithLp.ofLp_zero]
    exact Matrix.not_isLocalOneSidedQLipschitz_cubic_witness_fin_two
  have hrep0 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ x, g_star.rep t x = 0 :=
    CaratheodoryCk.rep_zero_ae
  have hx_star_sol : IsComponentODESolOn 0 1 0 f g_star.rep x_star := by
    refine ⟨zero_le_one,
      (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 2))
        ).lipschitzOnWith.absolutelyContinuousOnInterval, rfl, ?_⟩
    filter_upwards [hrep0] with t h0
    simpa only [f, x_star, h0 0, neg_zero, add_zero] using
      hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hx_hat_deriv_all : ∀ t : ℝ, HasDerivAt x_hat (Real.exp (-t) • v₀) t := fun t ↦ by
    simpa only [x_hat] using
      ((by simpa using ((hasDerivAt_id t).neg.exp).const_sub (1 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t)).smul_const v₀
  have hx_hat_ac : AbsolutelyContinuousOnInterval x_hat 0 1 := by
    have hcont_d : Continuous (fun s : ℝ ↦ Real.exp (-s) • v₀) :=
      (Real.continuous_exp.comp continuous_neg).smul continuous_const
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hcont_d.continuousOn.integrableOn_Icc).mpr fun t _ ↦ ?_).1
    exact eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hx_hat_deriv_all s) (hcont_d.intervalIntegrable 0 t)).symm
  have hx_hat_sol : IsComponentODESolOn 0 1 0 f g_hat.rep x_hat := by
    refine ⟨zero_le_one, hx_hat_ac, by simp [x_hat], ?_⟩
    filter_upwards [CaratheodoryCk.rep_mkOfPre_ae
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ v₀)
      (isPreCaratheodoryCk_const (volume.restrict (Ioo (0 : ℝ) 1)) 0 v₀)] with t hrep
    exact (hx_hat_deriv_all t).congr_deriv (by
      rw [hrep (x_hat t)]; dsimp only [f, x_hat]; rw [sub_smul, one_smul]; abel)
  have hloc_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      IsCoupledLocalOneSidedQLipschitz Q f g_star.rep t (x_hat t) ∧
        coupledLocalQLogLip Q f g_star.rep t (x_hat t) = -1 := by
    filter_upwards [hrep0] with t h0
    have hfn : (fun u : Fin 2 → ℝ ↦
        (f t (WithLp.toLp 2 u) (g_star.rep t (WithLp.toLp 2 u))).ofLp) = fun u ↦ -u := by
      ext u i; rw [h0 (WithLp.toLp 2 u)]; simp [f]
    refine ⟨?_, ?_⟩
    · rw [isCoupledLocalOneSidedQLipschitz_def, hfn, ← hneg_mv]
      exact Matrix.isLocalOneSidedQLipschitz_mulVec Matrix.PosDef.one (-1) (x_hat t).ofLp
    · rw [coupledLocalQLogLip_def, hfn]; exact hlog_neg_id (x_hat t).ofLp
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (-1 : ℝ)) (Ioo 0 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hlog_int : IntegrableOn
      (fun t ↦ coupledLocalQLogLip Q f g_star.rep t (x_hat t)) (Ioo 0 1) :=
    hconst_int.congr_fun_ae (hloc_ae.mono fun _ ht ↦ ht.2.symm)
  have hg_err : HasNormModelErrorBound 0 1 Set.univ g_hat.rep g_star.rep (fun _ _ ↦ 1) := by
    filter_upwards [CaratheodoryCk.rep_mkOfPre_ae
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ v₀)
      (isPreCaratheodoryCk_const (volume.restrict (Ioo (0 : ℝ) 1)) 0 v₀), hrep0] with
      t hhat hstar x _
    rw [hhat x, hstar x, sub_zero, hv₀_norm]
  have hbound := euclidQNorm_sub_le_of_componentSpace (Q := Q) Matrix.PosDef.one zero_le_one
    hx_hat_sol hx_star_sol (fun _ _ ↦ mem_univ _)
    (Eventually.of_forall fun _ _ _ _ _ _ _ ↦ by
      rw [euclidQNorm_one, one_mul]; dsimp only [f]; rw [add_sub_add_left_eq_sub])
    hg_err (hloc_ae.mono fun _ ht ↦ ht.1) hlog_int
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hpos_err : 0 < euclidQNorm Q (x_hat 1 - x_star 1) := by
    rw [euclidQNorm_one]; dsimp only [x_hat, x_star]
    rw [sub_zero, norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨happrox, hnot_cubic, hx_hat_sol, hx_star_sol,
    hloc_ae.mono fun _ ht ↦ ⟨ht.2, by linarith [ht.2]⟩, hpos_err, hbound⟩

end Witnesses

end Papers.arxiv_2411_09655

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "Weak Moment Methods for
   Statistical Inference: with an Application to Robust Estimation", arXiv:2604.23619 (v1),
   https://arxiv.org/abs/2604.23619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2604_23619.WeakModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Hampel Robustness of Weak Moment and Weak GMM Estimators

This module formalizes Section 4 of R. Labouriau,
*"Weak Moment Methods for Statistical Inference: with an Application to Robust Estimation"*
(`arXiv:2604.23619v1`) under standard Lean axioms, including genuine Hampel Gâteaux influence
function derivations, sharp Gaussian peak bounds, and counterexample-plus-repair resolutions for
the three sign and decay discrepancies logged in `README.md#formalization-notes`.

## Main declarations

* **Hampel infinitesimal framework (§4.1)**:
  * `Papers.arxiv_2604_23619.contaminatedMeasure`: point-contaminated measure
    `(1 - ε) P + ε δ_x`, probability preservation `isProbabilityMeasure_contaminatedMeasure`,
    exact weak-moment formula `weakMoment_contaminatedMeasure`, and directional derivatives
    `hasDerivWithinAt_weakMoment_contaminatedMeasure`, `hasDerivAt_contaminated_weakMoment`.
  * `Papers.arxiv_2604_23619.HasHampelInfluenceFun`: genuine Hampel Gâteaux influence function
    predicate `lim_{ε → 0⁺} ε⁻¹ (T((1 - ε) P + ε δ_x) - T(P)) = v` with uniqueness
    `HasHampelInfluenceFun.unique`.
  * `Papers.arxiv_2604_23619.mEstimatorInfluenceFun` and
    `Papers.arxiv_2604_23619.isBRobust_mEstimatorInfluenceFun_iff`.
* **Boundedness, smoothness, and Erratum 2 (§4.2)**:
  * `integral_weakMomentScore_eq_zero`, `abs_weakMomentScore_le`,
    `bddAbove_range_norm_weakMomentScore`, `contDiff_weakMomentScore`,
    `tendsto_schwartzMonomial_cocompact`, `tendsto_pow_mul_schwartzMonomial_cocompact`,
    `tendsto_weakMomentScore_cocompact`, `tendsto_zero_weakMomentScore_cocompact_iff`.
  * `not_tendsto_zero_weakMomentScore_of_ne_zero`, `exists_not_rapidlyDecreasing_weakMomentScore`:
    Erratum 2 counterexample showing the constant-shifted score fails rapid decrease when
    `m_j ≠ 0`, together with the sharp repair.
* **Scalar weak moment influence function and Erratum 1 (§4.2)**:
  * `hasDerivAt_weakMomentScore_param`, `deriv_weakMomentScore_param`,
    `integral_deriv_weakMomentScore`.
  * `hasHampelInfluenceFun_weakMomentEstimator`: genuine Gâteaux derivation of the repaired
    influence function `(x^j φ(x) - m(θ)) / m'(θ)`.
  * `mEstimatorInfluenceFun_neg_deriv_eq_weakMomentInfluenceFun`,
    `mEstimatorInfluenceFun_eq_weakMomentInfluenceFun`: bridge to Hampel's `M`-estimator formula.
  * `erratum_prop_IF_sign_counterexample`: Erratum 1 concrete sign counterexample on `𝒩(0, 1)`.
  * `integral_weakMomentInfluenceFun_eq_zero`, `integral_sq_weakMomentInfluenceFun_eq`.
* **Gross error sensitivity, redescent, and Gaussian kernel peaks (§4.2–4.3)**:
  * Guarded `isBRobust_weakMomentInfluenceFun`,
    `grossErrorSensitivity_weakMomentInfluenceFun_eq`,
    `grossErrorSensitivity_weakMomentInfluenceFun_le`.
  * `tendsto_weakMomentInfluenceFun_cocompact`,
    `tendsto_weakMomentInfluenceFun_cocompact_of_eq_zero`.
  * Public Gaussian peak lemmas: `gaussianKernelFun_self`, `mul_gaussianKernelFun_self`,
    `abs_mul_gaussianKernelFun_le`, `sq_mul_gaussianKernelFun_le`,
    `iSup_abs_mul_gaussianKernelFun`, `iSup_mul_gaussianKernelFun`,
    `iSup_abs_mul_gaussianKernelFun_sub`, `grossErrorSensitivity_gaussianKernel_one_eq`.
* **Multi-moment weak GMM influence function and Erratum 3 (§4.4)**:
  * `hasHampelInfluenceFun_weakGmmEstimator`: genuine Gâteaux derivation of the repaired GMM
    influence function `(Jᵀ W J)⁻¹ Jᵀ W Ψ(x)` with `J = ∂m/∂θ`.
  * `weakGmmInfluenceFun_neg_jacobian`, `erratum_prop_GMM_IF_sign_counterexample`: Erratum 3 sign
    identity and concrete counterexample on `𝒩(0, 1)`.
  * `weakGmmInfluenceFunBound`, `abs_weakGmmInfluenceFun_apply_le`,
    `norm_weakGmmInfluenceFun_le`, guarded `isBRobust_weakGmmInfluenceFun`, guarded
    `grossErrorSensitivity_weakGmmInfluenceFun_le`, `tendsto_weakGmmInfluenceFun_cocompact`,
    `weakGmmInfluenceFun_fin_one_eq_weakMomentInfluenceFun`.
* **Non-vacuity witness**:
  * `nonvacuity_gaussianKernel_robustness`.

## Source correspondence

* Section 4.1: Hampel Gâteaux influence function,
  gross error sensitivity, and `B`-robustness.
* Section 4.2: boundedness and smoothness of the weak moment score,
  Erratum 2, repaired weak moment influence function, Erratum 1, and gross error sensitivity.
* Section 4.3: redescending behavior and sharp Gaussian kernel bandwidth scaling.
* Section 4.4: multi-moment
  weak GMM influence function, Erratum 3, guarded `B`-robustness, and scalar specialization.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology NNReal ENNReal SchwartzMap Matrix

namespace Papers.arxiv_2604_23619

/-! ### 1. Hampel Infinitesimal Framework (§4.1) -/

/-- The point-contaminated measure `(1 - ε) • P + ε • δ_x` used in Hampel's infinitesimal
robustness framework. -/
def contaminatedMeasure (P : Measure ℝ) (ε : ℝ≥0∞) (x : ℝ) : Measure ℝ :=
  (1 - ε) • P + ε • Measure.dirac x

theorem contaminatedMeasure_def (P : Measure ℝ) (ε : ℝ≥0∞) (x : ℝ) :
    contaminatedMeasure P ε x = (1 - ε) • P + ε • Measure.dirac x := by
  rfl

@[simp, grind =]
theorem contaminatedMeasure_zero (P : Measure ℝ) (x : ℝ) :
    contaminatedMeasure P 0 x = P := by
  simp [contaminatedMeasure]

/-- Point contamination of a probability measure `P` by weight `ε ≤ 1` yields a probability
measure. -/
theorem isProbabilityMeasure_contaminatedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ≥0∞} (hε : ε ≤ 1) (x : ℝ) :
    IsProbabilityMeasure (contaminatedMeasure P ε x) := by
  refine ⟨?_⟩
  simp only [contaminatedMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact tsub_add_cancel_of_le hε

/-- Exact affine formula for the `j`-th weak moment of a point-contaminated probability measure
`(1 - ε) P + ε δ_x` with `0 ≤ ε ≤ 1`. -/
theorem weakMoment_contaminatedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ j =
      (1 - ε) * weakMoment P φ j + ε * (x ^ j * φ x) := by
  have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal ε = ENNReal.ofReal (1 - ε) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hε0]
  have hfin1 : IsFiniteMeasure ((1 - ENNReal.ofReal ε) • P) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal ε • Measure.dirac x) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hint1 : Integrable (fun y : ℝ ↦ y ^ j * φ y) ((1 - ENNReal.ofReal ε) • P) :=
    integrable_pow_mul_schwartz _ φ j
  have hint2 : Integrable (fun y : ℝ ↦ y ^ j * φ y) (ENNReal.ofReal ε • Measure.dirac x) :=
    integrable_pow_mul_schwartz _ φ j
  rw [weakMoment_def, contaminatedMeasure, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure, h1_sub,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0,
    smul_eq_mul, smul_eq_mul, integral_dirac, weakMoment_def]

/-- The derivative at `ε = 0` of the affine contaminated weak moment
`ε ↦ (1 - ε) * weakMoment P φ j + ε * (x ^ j * φ x)` equals the weak moment score at `x`. -/
theorem hasDerivAt_contaminated_weakMoment (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (1 - ε) * weakMoment P φ j + ε * (x ^ j * φ x))
      (weakMomentScore φ j (weakMoment P φ j) x) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ (1 - ε) * weakMoment P φ j) (-weakMoment P φ j) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const
      (weakMoment P φ j)
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε * (x ^ j * φ x)) (x ^ j * φ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (x ^ j * φ x)
  rw [weakMomentScore_apply, sub_eq_neg_add]
  exact h1.add h2

/-- Right-hand directional derivative at `ε = 0` of the contaminated weak moment functional
`ε ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ j`. -/
theorem hasDerivWithinAt_weakMoment_contaminatedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (x : ℝ) :
    HasDerivWithinAt
      (fun ε : ℝ ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ j)
      (weakMomentScore φ j (weakMoment P φ j) x) (Set.Ioi 0) 0 := by
  refine (hasDerivAt_contaminated_weakMoment P φ j x).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with ε hε
    exact weakMoment_contaminatedMeasure P φ j hε.1.le hε.2.le x
  · simp [contaminatedMeasure_zero]

/-- Genuine Hampel Gâteaux influence function predicate: `v` is the influence function of a
statistical functional `T : Measure ℝ → E` at `P` and point `x` if
`ε⁻¹ • (T((1 - ε) P + ε δ_x) - T(P)) → v` as `ε → 0⁺`. -/
def HasHampelInfluenceFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Measure ℝ → E) (P : Measure ℝ) (x : ℝ) (v : E) : Prop :=
  Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T (contaminatedMeasure P (ENNReal.ofReal ε) x) - T P))
    (𝓝[>] 0) (𝓝 v)

theorem hasHampelInfluenceFun_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Measure ℝ → E) (P : Measure ℝ) (x : ℝ) (v : E) :
    HasHampelInfluenceFun T P x v =
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T (contaminatedMeasure P (ENNReal.ofReal ε) x) - T P))
        (𝓝[>] 0) (𝓝 v) := by
  rfl

@[simp, grind =]
theorem hasHampelInfluenceFun_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Measure ℝ → E) (P : Measure ℝ) (x : ℝ) (v : E) :
    HasHampelInfluenceFun T P x v ↔
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (T (contaminatedMeasure P (ENNReal.ofReal ε) x) - T P))
        (𝓝[>] 0) (𝓝 v) := by
  rfl

/-- Uniqueness of the Hampel Gâteaux influence function at a given law `P` and point `x`. -/
theorem HasHampelInfluenceFun.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Measure ℝ → E} {P : Measure ℝ} {x : ℝ} {v₁ v₂ : E}
    (h₁ : HasHampelInfluenceFun T P x v₁) (h₂ : HasHampelInfluenceFun T P x v₂) :
    v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The general scalar `M`-estimator influence function `-M⁻¹ * ψ x`. -/
def mEstimatorInfluenceFun (M : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -M⁻¹ * ψ x

theorem mEstimatorInfluenceFun_def (M : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    mEstimatorInfluenceFun M ψ x = -M⁻¹ * ψ x := by
  rfl

@[simp, grind =]
theorem mEstimatorInfluenceFun_apply (M : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    mEstimatorInfluenceFun M ψ x = -M⁻¹ * ψ x := by
  rfl

/-- For a nonzero sensitivity constant `M`, `B`-robustness of `mEstimatorInfluenceFun M ψ` is
equivalent to global boundedness of the score `ψ`. -/
theorem isBRobust_mEstimatorInfluenceFun_iff {M : ℝ} (hM : M ≠ 0) (ψ : ℝ → ℝ) :
    IsBRobust (mEstimatorInfluenceFun M ψ) ↔ BddAbove (Set.range fun x ↦ ‖ψ x‖) := by
  have hM_abs : 0 < |M| := abs_pos.mpr hM
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨|M| * C, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨|M|⁻¹ * C, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    have hx : ‖mEstimatorInfluenceFun M ψ x‖ ≤ C := hC ⟨x, rfl⟩
    simp only [mEstimatorInfluenceFun_apply, norm_mul, norm_neg, norm_inv,
      Real.norm_eq_abs] at hx ⊢
    calc |ψ x| = |M| * (|M|⁻¹ * |ψ x|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hM_abs.ne', one_mul]
      _ ≤ |M| * C := mul_le_mul_of_nonneg_left hx hM_abs.le
  · rintro _ ⟨x, rfl⟩
    have hx : ‖ψ x‖ ≤ C := hC ⟨x, rfl⟩
    simp only [mEstimatorInfluenceFun_apply, norm_mul, norm_neg, norm_inv,
      Real.norm_eq_abs] at hx ⊢
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hM_abs.le)

/-! ### 2. Boundedness, Smoothness, and Erratum 2 on Rapid Decrease (§4.2) -/

/-- Under a probability measure `P`, the weak moment score centered at `weakMoment P φ j` has
expectation zero. -/
theorem integral_weakMomentScore_eq_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    ∫ x, weakMomentScore φ j (weakMoment P φ j) x ∂P = 0 := by
  simp only [weakMomentScore_apply, weakMoment_def]
  rw [integral_sub (integrable_pow_mul_schwartz P φ j) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

/-- Uniform pointwise bound on the weak moment score in terms of the Schwartz sup-seminorm of
`schwartzMonomial j φ` and `|m_j|`. -/
theorem abs_weakMomentScore_le (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j x : ℝ) :
    |weakMomentScore φ j m_j x| ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial j φ) + |m_j| := by
  rw [weakMomentScore_apply, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (abs_pow_mul_schwartz_le_seminorm φ j x) le_rfl

/-- Every weak moment score is globally bounded on `ℝ`. -/
theorem bddAbove_range_norm_weakMomentScore (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j : ℝ) :
    BddAbove (Set.range fun x ↦ ‖weakMomentScore φ j m_j x‖) := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial j φ) + |m_j|, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs]
  exact abs_weakMomentScore_le φ j m_j x

/-- Every weak moment score is `C^∞` smooth on `ℝ`. -/
theorem contDiff_weakMomentScore (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weakMomentScore φ j m_j) := by
  have h_eq : weakMomentScore φ j m_j = fun x ↦ schwartzMonomial j φ x - m_j := by
    ext x
    simp
  rw [h_eq]
  exact ((schwartzMonomial j φ).smooth ⊤).sub contDiff_const

/-- The data-dependent term `x ↦ x ^ j * φ x` vanishes at infinity along `cocompact ℝ`. -/
theorem tendsto_schwartzMonomial_cocompact (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ j * φ x) (cocompact ℝ) (𝓝 0) := by
  have h_eq : (fun x : ℝ ↦ x ^ j * φ x) = schwartzMonomial j φ := by
    ext x
    simp
  rw [h_eq]
  exact (schwartzMonomial j φ).tendsto_cocompact

/-- Rapid decrease of the data-dependent part `x ↦ x ^ j * φ x` of the weak moment score:
`|x| ^ k * |x ^ j * φ x| → 0` along `cocompact ℝ` for every `k : ℕ`. -/
theorem tendsto_pow_mul_schwartzMonomial_cocompact (φ : 𝓢(ℝ, ℝ)) (j k : ℕ) :
    Tendsto (fun x : ℝ ↦ |x| ^ k * |x ^ j * φ x|) (cocompact ℝ) (𝓝 0) := by
  have h_eq : (fun x : ℝ ↦ |x| ^ k * |x ^ j * φ x|) =
      fun x : ℝ ↦ ‖schwartzMonomial (k + j) φ x‖ := by
    ext x
    simp only [schwartzMonomial_apply, Real.norm_eq_abs, pow_add, mul_assoc, abs_mul, abs_pow]
  simpa only [h_eq, norm_zero] using (schwartzMonomial (k + j) φ).tendsto_cocompact.norm

/-- The weak moment score redescends to the finite constant `-m_j` as `|x| → ∞`. -/
theorem tendsto_weakMomentScore_cocompact (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j : ℝ) :
    Tendsto (weakMomentScore φ j m_j) (cocompact ℝ) (𝓝 (-m_j)) := by
  have h_eq : weakMomentScore φ j m_j = fun x ↦ x ^ j * φ x - m_j := by
    ext x
    simp
  rw [h_eq]
  simpa only [zero_sub] using (tendsto_schwartzMonomial_cocompact φ j).sub tendsto_const_nhds

/-- The weak moment score vanishes at infinity if and only if `m_j = 0`. -/
theorem tendsto_zero_weakMomentScore_cocompact_iff (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j : ℝ) :
    Tendsto (weakMomentScore φ j m_j) (cocompact ℝ) (𝓝 0) ↔ m_j = 0 := by
  constructor
  · intro h0
    have heq : -m_j = 0 :=
      tendsto_nhds_unique (tendsto_weakMomentScore_cocompact φ j m_j) h0
    exact neg_eq_zero.mp heq
  · rintro rfl
    simpa only [neg_zero] using tendsto_weakMomentScore_cocompact φ j 0

/-- **Erratum 2 (general counterexample to rapid decrease of the weak moment score)**:
whenever `m_j ≠ 0`, `weakMomentScore φ j m_j` does not tend to `0` at infinity (it tends to
`-m_j ≠ 0`), and therefore is not rapidly decreasing. -/
theorem not_tendsto_zero_weakMomentScore_of_ne_zero (φ : 𝓢(ℝ, ℝ)) (j : ℕ) {m_j : ℝ}
    (hm : m_j ≠ 0) :
    ¬ Tendsto (weakMomentScore φ j m_j) (cocompact ℝ) (𝓝 0) :=
  fun h ↦ hm ((tendsto_zero_weakMomentScore_cocompact_iff φ j m_j).mp h)

/-- For any probability measure `P` and strictly positive Schwartz kernel `φ`, the zeroth weak
moment `weakMoment P φ 0` is strictly positive. -/
theorem weakMoment_zero_pos_of_isPositiveSchwartzKernel (P : Measure ℝ) [IsProbabilityMeasure P]
    {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) :
    0 < weakMoment P φ 0 := by
  rw [weakMoment_def]
  have hnonneg : (0 : ℝ → ℝ) ≤ fun x : ℝ ↦ x ^ 0 * φ x := by
    intro x
    change (0 : ℝ) ≤ x ^ 0 * φ x
    simpa only [pow_zero, one_mul] using hφ.nonneg x
  rw [integral_pos_iff_support_of_nonneg hnonneg (integrable_pow_mul_schwartz P φ 0)]
  have hsupp : Function.support (fun x : ℝ ↦ x ^ 0 * φ x) = Set.univ := by
    ext x
    simp only [Function.mem_support, pow_zero, one_mul, Set.mem_univ, iff_true]
    exact hφ.ne_zero x
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- **Erratum 2 (concrete counterexample on the standard Gaussian model)**: for `P = 𝒩(0, 1)`,
`φ = φ₁` (unit-bandwidth Gaussian kernel), and `j = 0`, the zeroth weak moment is strictly
positive, so the score `ψ₀(·; P; φ₁)` neither vanishes at infinity nor is rapidly decreasing. -/
theorem exists_not_rapidlyDecreasing_weakMomentScore :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    0 < weakMoment P φ 0 ∧
      ¬ Tendsto (weakMomentScore φ 0 (weakMoment P φ 0)) (cocompact ℝ) (𝓝 0) ∧
      ¬ ∀ k : ℕ, Tendsto
          (fun x : ℝ ↦ |x| ^ k * |weakMomentScore φ 0 (weakMoment P φ 0) x|)
          (cocompact ℝ) (𝓝 0) := by
  intro P φ
  have hpos : 0 < weakMoment P φ 0 :=
    weakMoment_zero_pos_of_isPositiveSchwartzKernel P
      (isPositiveSchwartzKernel_gaussianKernel 1 zero_lt_one)
  have hnot0 : ¬ Tendsto (weakMomentScore φ 0 (weakMoment P φ 0)) (cocompact ℝ) (𝓝 0) :=
    not_tendsto_zero_weakMomentScore_of_ne_zero φ 0 hpos.ne'
  refine ⟨hpos, hnot0, ?_⟩
  intro hrapid
  have h0 := hrapid 0
  simp only [pow_zero, one_mul] at h0
  exact hnot0 (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0))

/-- **Sharp repair of Proposition 4.1**: every weak moment score is bounded, `C^∞`, and converges
to `-m_j` at infinity, while its data-dependent part `x ↦ ψ_j(x) + m_j = x ^ j * φ x` is rapidly
decreasing. -/
theorem weakMomentScore_bounded_smooth_and_shift_rapidlyDecreasing (φ : 𝓢(ℝ, ℝ)) (j : ℕ)
    (m_j : ℝ) :
    BddAbove (Set.range fun x ↦ ‖weakMomentScore φ j m_j x‖) ∧
      ContDiff ℝ (⊤ : ℕ∞) (weakMomentScore φ j m_j) ∧
      Tendsto (weakMomentScore φ j m_j) (cocompact ℝ) (𝓝 (-m_j)) ∧
      ∀ k : ℕ, Tendsto
        (fun x : ℝ ↦ |x| ^ k * |weakMomentScore φ j m_j x + m_j|)
        (cocompact ℝ) (𝓝 0) := by
  refine ⟨bddAbove_range_norm_weakMomentScore φ j m_j, contDiff_weakMomentScore φ j m_j,
    tendsto_weakMomentScore_cocompact φ j m_j, fun k ↦ ?_⟩
  have h_eq : (fun x : ℝ ↦ |x| ^ k * |weakMomentScore φ j m_j x + m_j|) =
      fun x : ℝ ↦ |x| ^ k * |x ^ j * φ x| := by
    ext x
    simp [weakMomentScore_apply]
  rw [h_eq]
  exact tendsto_pow_mul_schwartzMonomial_cocompact φ j k

/-! ### 3. Scalar Weak Moment Influence Function and Erratum 1 (§4.2) -/

/-- Parameter derivative of `θ' ↦ weakMomentScore φ j (m θ') x`. -/
theorem hasDerivAt_weakMomentScore_param (φ : 𝓢(ℝ, ℝ)) (j : ℕ) {m : ℝ → ℝ} {θ d : ℝ}
    (hm : HasDerivAt m d θ) (x : ℝ) :
    HasDerivAt (fun θ' ↦ weakMomentScore φ j (m θ') x) (-d) θ := by
  simpa only [weakMomentScore_apply] using hm.const_sub (x ^ j * φ x)

/-- Parameter derivative formula `∂_θ ψ_j(x; θ; φ) = -m'(θ)`. -/
theorem deriv_weakMomentScore_param (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) :
    deriv (fun θ' ↦ weakMomentScore φ j (m θ') x) θ = -deriv m θ := by
  simp only [weakMomentScore_apply, deriv_const_sub]

/-- Expected score sensitivity `M(θ) = ∫ ∂_θ ψ_j(x; θ; φ) dP(x) = -m'(θ)`. -/
theorem integral_deriv_weakMomentScore (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ : ℝ) :
    ∫ x, deriv (fun θ' ↦ weakMomentScore φ j (m θ') x) θ ∂P = -deriv m θ := by
  simp_rw [deriv_weakMomentScore_param]
  simp

/-- **Genuine Hampel Gâteaux derivation of Repaired Proposition 4.2**: if a scalar statistical
functional `T` satisfies `T P = θ`, `m θ = weakMoment P φ j`, `m` is differentiable at `θ` with
`deriv m θ ≠ 0`, `T` is right-continuous along point contamination at `x`, and `T` solves the
contaminated weak moment equation `m (T F_ε) = weakMoment F_ε φ j` for small `ε > 0`, then `T`
has Hampel influence function `weakMomentInfluenceFun φ j m θ x = (x^j φ(x) - m(θ)) / m'(θ)`. -/
theorem hasHampelInfluenceFun_weakMomentEstimator
    (P : Measure ℝ) [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : ℕ)
    {m : ℝ → ℝ} {θ : ℝ} {T : Measure ℝ → ℝ} (x : ℝ)
    (hT_P : T P = θ)
    (hm_P : m θ = weakMoment P φ j)
    (hm_deriv : HasDerivAt m (deriv m θ) θ)
    (hd : deriv m θ ≠ 0)
    (hT_cont : Tendsto (fun ε : ℝ ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) x))
      (𝓝[>] 0) (𝓝 θ))
    (hT_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      m (T (contaminatedMeasure P (ENNReal.ofReal ε) x)) =
        weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ j) :
    HasHampelInfluenceFun T P x (weakMomentInfluenceFun φ j m θ x) := by
  let t : ℝ → ℝ := fun ε ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) x)
  let q : ℝ → ℝ := Function.update (slope m θ) θ (deriv m θ)
  have hq_mul : ∀ u : ℝ, q u * (u - θ) = m u - m θ := by
    intro u
    by_cases hu : u = θ
    · subst hu
      simp
    · simp only [q, Function.update_of_ne hu, slope_def_field]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
  have hq_cont : Tendsto q (𝓝 θ) (𝓝 (deriv m θ)) := by
    have hslope : Tendsto (slope m θ) (𝓝[≠] θ) (𝓝 (deriv m θ)) :=
      hasDerivAt_iff_tendsto_slope.mp hm_deriv
    have hq_within : Tendsto q (𝓝[≠] θ) (𝓝 (deriv m θ)) :=
      hslope.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ θ)
        simp [q, Function.update_of_ne hu])
    rw [← nhdsNE_sup_pure θ, tendsto_sup]
    refine ⟨hq_within, ?_⟩
    simpa [q] using tendsto_pure_nhds q θ
  have hqt : Tendsto (fun ε : ℝ ↦ q (t ε)) (𝓝[>] 0) (𝓝 (deriv m θ)) :=
    hq_cont.comp hT_cont
  have hqt_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q (t ε) ≠ 0 :=
    hqt.eventually_ne hd
  have h_ev : (fun ε : ℝ ↦ ε⁻¹ • (t ε - T P)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (x ^ j * φ x - m θ) / q (t ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hT_eq, hqt_ne] with ε hε heq hq0
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hmom : m (t ε) - m θ = ε * (x ^ j * φ x - m θ) := by
      rw [heq, weakMoment_contaminatedMeasure P φ j hε.1.le hε.2.le x, ← hm_P]
      ring
    have hprod : q (t ε) * (t ε - θ) = ε * (x ^ j * φ x - m θ) := by
      rw [hq_mul (t ε), hmom]
    rw [hT_P, smul_eq_mul]
    field_simp [hε0, hq0]
    linarith [hprod]
  rw [hasHampelInfluenceFun_iff]
  refine (tendsto_const_nhds.div hqt hd).congr' h_ev.symm

/-- Bridge to Hampel's scalar `M`-estimator formula with sensitivity `-deriv m θ`. -/
theorem mEstimatorInfluenceFun_neg_deriv_eq_weakMomentInfluenceFun
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) :
    mEstimatorInfluenceFun (-deriv m θ) (weakMomentScore φ j (m θ)) x =
      weakMomentInfluenceFun φ j m θ x := by
  simp only [mEstimatorInfluenceFun_apply, weakMomentInfluenceFun_apply, weakMomentScore_apply,
    neg_inv, neg_neg]
  ring

/-- Bridge to Hampel's `M`-estimator formula using `M(θ) = ∫ ∂_θ ψ_j(y; θ; φ) dP(y) = -m'(θ)`. -/
theorem mEstimatorInfluenceFun_eq_weakMomentInfluenceFun (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) :
    mEstimatorInfluenceFun (∫ y, deriv (fun ϑ ↦ weakMomentScore φ j (m ϑ) y) θ ∂P)
      (weakMomentScore φ j (m θ)) x =
      weakMomentInfluenceFun φ j m θ x := by
  rw [integral_deriv_weakMomentScore]
  exact mEstimatorInfluenceFun_neg_deriv_eq_weakMomentInfluenceFun φ j m θ x

private lemma weakMoment_gaussianReal_zero_one_one :
    weakMoment (gaussianReal 0 1) (gaussianKernel 1 zero_lt_one) 1 = 0 := by
  rw [weakMoment_def]
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hcont : Continuous (fun x : ℝ ↦ x ^ 1 * gaussianKernel 1 zero_lt_one x) := by
    have h_eq : (fun x : ℝ ↦ x ^ 1 * gaussianKernel 1 zero_lt_one x) =
        schwartzMonomial 1 (gaussianKernel 1 zero_lt_one) := by
      ext x
      simp
    rw [h_eq]
    exact (schwartzMonomial 1 (gaussianKernel 1 zero_lt_one)).continuous
  have hneg : ∫ x, x ^ 1 * gaussianKernel 1 zero_lt_one x ∂gaussianReal 0 1 =
      -(∫ x, x ^ 1 * gaussianKernel 1 zero_lt_one x ∂gaussianReal 0 1) := by
    conv_lhs => rw [← hmap]
    rw [integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable]
    have hodd : (fun x : ℝ ↦ (-x) ^ 1 * gaussianKernel 1 zero_lt_one (-x)) =
        fun x : ℝ ↦ -(x ^ 1 * gaussianKernel 1 zero_lt_one x) := by
      ext x
      simp [gaussianKernel_apply]
    rw [hodd, integral_neg]
  linarith

/-- **Erratum 1 (counterexample to the printed sign in Proposition 4.2)**: on `P = 𝒩(0, 1)` with
unit-bandwidth Gaussian kernel `φ₁`, moment order `j = 1`, `m = id`, `θ = 0`, `x = 1`, and the
exact statistical functional `T F = weakMoment F φ₁ 1`, the true Hampel influence function equals
`weakMomentInfluenceFun φ₁ 1 id 0 1 = e^{-1/2} > 0` (matching Hampel's `M`-estimator formula),
which strictly differs from the printed negated formula `(m 0 - 1^1 φ₁(1)) / m'(0) = -e^{-1/2} < 0`.
-/
theorem erratum_prop_IF_sign_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    let m : ℝ → ℝ := id
    let T : Measure ℝ → ℝ := fun F ↦ weakMoment F φ 1
    HasHampelInfluenceFun T P 1 (weakMomentInfluenceFun φ 1 m 0 1) ∧
      mEstimatorInfluenceFun (∫ y, deriv (fun ϑ ↦ weakMomentScore φ 1 (m ϑ) y) 0 ∂P)
        (weakMomentScore φ 1 (m 0)) 1 = weakMomentInfluenceFun φ 1 m 0 1 ∧
      0 < weakMomentInfluenceFun φ 1 m 0 1 ∧
      (m 0 - (1 : ℝ) ^ 1 * φ 1) / deriv m 0 < 0 ∧
      weakMomentInfluenceFun φ 1 m 0 1 ≠ (m 0 - (1 : ℝ) ^ 1 * φ 1) / deriv m 0 ∧
      ¬ HasHampelInfluenceFun T P 1 ((m 0 - (1 : ℝ) ^ 1 * φ 1) / deriv m 0) := by
  intro P φ m T
  have hm0 : weakMoment P φ 1 = 0 := weakMoment_gaussianReal_zero_one_one
  have hT_P : T P = 0 := hm0
  have hm_P : m 0 = weakMoment P φ 1 := hm0.symm
  have hm_deriv : HasDerivAt m (deriv m 0) 0 := by
    rw [deriv_id]
    exact hasDerivAt_id 0
  have hd : deriv m 0 ≠ 0 := by
    rw [deriv_id]
    exact one_ne_zero
  have hT_cont : Tendsto (fun ε : ℝ ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h_ev : (fun ε : ℝ ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) 1)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (1 - ε) * weakMoment P φ 1 + ε * ((1 : ℝ) ^ 1 * φ 1) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact weakMoment_contaminatedMeasure P φ 1 hε.1.le hε.2.le 1
    have hlim : Tendsto
        (fun ε : ℝ ↦ (1 - ε) * weakMoment P φ 1 + ε * ((1 : ℝ) ^ 1 * φ 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * (0 : ℝ) + ε * ((1 : ℝ) ^ 1 * φ 1))
          (𝓝 0) (𝓝 ((1 - 0) * 0 + 0 * ((1 : ℝ) ^ 1 * φ 1))) :=
        ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds).add
          (tendsto_id.mul tendsto_const_nhds)
      simp only [hm0, sub_zero, mul_zero, zero_mul, add_zero] at h0 ⊢
      exact h0.mono_left nhdsWithin_le_nhds
    exact hlim.congr' h_ev.symm
  have hIF : HasHampelInfluenceFun T P 1 (weakMomentInfluenceFun φ 1 m 0 1) :=
    hasHampelInfluenceFun_weakMomentEstimator P φ 1 1 hT_P hm_P hm_deriv hd hT_cont
      (Eventually.of_forall fun _ ↦ rfl)
  have hbridge := mEstimatorInfluenceFun_eq_weakMomentInfluenceFun P φ 1 m 0 1
  have hval_pos : 0 < weakMomentInfluenceFun φ 1 m 0 1 := by
    simp only [weakMomentInfluenceFun_apply, m, deriv_id, id_eq, pow_one, one_mul, sub_zero,
      div_one, φ, gaussianKernel_apply]
    exact gaussianKernelFun_pos 1 1
  have hwrong_neg : (m 0 - (1 : ℝ) ^ 1 * φ 1) / deriv m 0 < 0 := by
    simp only [m, deriv_id, id_eq, pow_one, one_mul, zero_sub, div_one, φ, gaussianKernel_apply,
      neg_lt_zero]
    exact gaussianKernelFun_pos 1 1
  have hne : weakMomentInfluenceFun φ 1 m 0 1 ≠ (m 0 - (1 : ℝ) ^ 1 * φ 1) / deriv m 0 :=
    ne_of_gt (hwrong_neg.trans hval_pos)
  exact ⟨hIF, hbridge, hval_pos, hwrong_neg, hne, fun hbad ↦ hne (hIF.unique hbad)⟩

/-- Under `P`, the weak moment influence function has expectation zero when `m θ = weakMoment P φ j`
and `deriv m θ ≠ 0`. -/
theorem integral_weakMomentInfluenceFun_eq_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ : ℝ) (hm : m θ = weakMoment P φ j)
    (hd : deriv m θ ≠ 0) :
    ∫ x, weakMomentInfluenceFun φ j m θ x ∂P = 0 := by
  apply mul_left_cancel₀ hd
  rw [mul_zero, ← integral_const_mul]
  have h_eq : (fun x ↦ deriv m θ * weakMomentInfluenceFun φ j m θ x) =
      weakMomentScore φ j (weakMoment P φ j) := by
    ext x
    rw [weakMomentInfluenceFun_eq_weakMomentScore_div, mul_div_cancel₀ _ hd, hm]
  rw [h_eq]
  exact integral_weakMomentScore_eq_zero P φ j

/-- Asymptotic variance formula `∫ IF(x)^2 dP(x) = ({}^{(φ^2)}m_{2j} - ({}^{(φ)}m_j)^2) / m'(θ)^2`
for the weak moment influence function under `deriv m θ ≠ 0`. -/
theorem integral_sq_weakMomentInfluenceFun_eq (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ : ℝ) (hm : m θ = weakMoment P φ j)
    (hd : deriv m θ ≠ 0) :
    ∫ x, (weakMomentInfluenceFun φ j m θ x) ^ 2 ∂P =
      (weakMoment P (schwartzSq φ) (2 * j) - (weakMoment P φ j) ^ 2) / (deriv m θ) ^ 2 := by
  have hd2 : (deriv m θ) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  rw [eq_div_iff hd2, ← integral_mul_const]
  have h_eq : (fun x ↦ (weakMomentInfluenceFun φ j m θ x) ^ 2 * (deriv m θ) ^ 2) =
      fun x ↦ (x ^ j * φ x - measureWeakExpectation P φ (fun y ↦ y ^ j)) ^ 2 := by
    ext x
    rw [weakMomentInfluenceFun_apply, div_pow, div_mul_cancel₀ _ hd2, hm,
      weakMoment_eq_measureWeakExpectation]
  rw [h_eq, integral_sq_sub_measureWeakExpectation P φ (hasTemperateGrowth_pow j),
    ← weakMoment_eq_measureWeakExpectation]
  congr 1
  rw [weakMoment_def, measureWeakExpectation_def]
  congr 1
  ext x
  rw [mul_comm 2 j, pow_mul]

/-! ### 4. Corollary 4.3, Redescent, and Sharp Gaussian Kernel Peaks (§4.2–4.3) -/

/-- **Corollary 4.3 (`B`-robustness of the scalar weak moment estimator)** under `deriv m θ ≠ 0`. -/
theorem isBRobust_weakMomentInfluenceFun (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ : ℝ)
    (hd : deriv m θ ≠ 0) :
    IsBRobust (weakMomentInfluenceFun φ j m θ) := by
  have h_eq : weakMomentInfluenceFun φ j m θ =
      mEstimatorInfluenceFun (-deriv m θ) (weakMomentScore φ j (m θ)) := by
    ext x
    exact (mEstimatorInfluenceFun_neg_deriv_eq_weakMomentInfluenceFun φ j m θ x).symm
  rw [h_eq, isBRobust_mEstimatorInfluenceFun_iff (neg_ne_zero.mpr hd)]
  exact bddAbove_range_norm_weakMomentScore φ j (m θ)

/-- **Corollary 4.3 (Exact gross error sensitivity formula)** under `deriv m θ ≠ 0`:
`GES(T_{ψ_j}, F_θ) = (⨆ x, |x^j φ(x) - m(θ)|) / |m'(θ)|`. -/
theorem grossErrorSensitivity_weakMomentInfluenceFun_eq (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ)
    (θ : ℝ) (hd : deriv m θ ≠ 0) :
    grossErrorSensitivity (weakMomentInfluenceFun φ j m θ) =
      (⨆ x : ℝ, |x ^ j * φ x - m θ|) / |deriv m θ| := by
  have hpos : 0 < |deriv m θ| := abs_pos.mpr hd
  rw [grossErrorSensitivity_def, eq_div_iff hpos.ne', Real.iSup_mul_of_nonneg hpos.le]
  congr 1
  ext x
  rw [weakMomentInfluenceFun_apply, Real.norm_eq_abs, abs_div, div_mul_cancel₀ _ hpos.ne']

/-- **Corollary 4.3 (Finite Schwartz-seminorm upper bound on gross error sensitivity)** under
`deriv m θ ≠ 0`. -/
theorem grossErrorSensitivity_weakMomentInfluenceFun_le (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ)
    (θ : ℝ) (hd : deriv m θ ≠ 0) :
    grossErrorSensitivity (weakMomentInfluenceFun φ j m θ) ≤
      (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial j φ) + |m θ|) / |deriv m θ| := by
  rw [grossErrorSensitivity_weakMomentInfluenceFun_eq φ j m θ hd]
  exact div_le_div_of_nonneg_right (ciSup_le (abs_weakMomentScore_le φ j (m θ))) (abs_nonneg _)

/-- **Redescending character of the scalar weak moment influence function**: as `|x| → ∞`,
`weakMomentInfluenceFun φ j m θ x → -m θ / deriv m θ`. -/
theorem tendsto_weakMomentInfluenceFun_cocompact (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ : ℝ) :
    Tendsto (weakMomentInfluenceFun φ j m θ) (cocompact ℝ) (𝓝 (-m θ / deriv m θ)) := by
  have h_eq : weakMomentInfluenceFun φ j m θ =
      fun x ↦ weakMomentScore φ j (m θ) x / deriv m θ := by
    ext x
    rfl
  rw [h_eq]
  exact (tendsto_weakMomentScore_cocompact φ j (m θ)).div_const (deriv m θ)

/-- When `m θ = 0`, the scalar weak moment influence function redescends to `0` at infinity. -/
theorem tendsto_weakMomentInfluenceFun_cocompact_of_eq_zero (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ)
    (θ : ℝ) (hm : m θ = 0) :
    Tendsto (weakMomentInfluenceFun φ j m θ) (cocompact ℝ) (𝓝 0) := by
  simpa only [hm, neg_zero, zero_div] using tendsto_weakMomentInfluenceFun_cocompact φ j m θ

/-- At `x = σ > 0`, `gaussianKernelFun σ σ = (√e)⁻¹`. -/
theorem gaussianKernelFun_self {σ : ℝ} (hσ : 0 < σ) :
    gaussianKernelFun σ σ = (√(Real.exp 1))⁻¹ := by
  rw [gaussianKernelFun_def]
  have h_arg : -σ ^ 2 / (2 * σ ^ 2) = -(1 / 2 : ℝ) := by
    have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  rw [h_arg]
  refine (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp ?_
  rw [sq, ← Real.exp_add, inv_pow, Real.sq_sqrt (Real.exp_pos 1).le, ← Real.exp_neg]
  ring_nf

/-- Value of `x * gaussianKernelFun σ x` at its peak `x = σ > 0`: `σ / √e`. -/
theorem mul_gaussianKernelFun_self {σ : ℝ} (hσ : 0 < σ) :
    σ * gaussianKernelFun σ σ = σ / √(Real.exp 1) := by
  rw [gaussianKernelFun_self hσ, div_eq_mul_inv]

/-- Sharp pointwise upper bound `|x * gaussianKernelFun σ x| ≤ σ / √e` for `σ > 0`. -/
theorem abs_mul_gaussianKernelFun_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    |x * gaussianKernelFun σ x| ≤ σ / √(Real.exp 1) := by
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (Real.exp_pos 1).le]
  have hexp_sq : (gaussianKernelFun σ x) ^ 2 = Real.exp (-(x ^ 2 / σ ^ 2)) := by
    rw [gaussianKernelFun_def, sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq]
  let u : ℝ := x ^ 2 / σ ^ 2
  have hu : u ≤ Real.exp (u - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (u - 1)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hx2 : x ^ 2 = σ ^ 2 * u := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ hσ2.ne']
  calc x ^ 2 * Real.exp (-u) = σ ^ 2 * (u * Real.exp (-u)) := by rw [hx2, mul_assoc]
    _ ≤ σ ^ 2 * (Real.exp (u - 1) * Real.exp (-u)) := by gcongr
    _ = σ ^ 2 * Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    _ = σ ^ 2 / Real.exp 1 := by rw [Real.exp_neg, div_eq_mul_inv]

/-- Sharp pointwise upper bound `x ^ 2 * gaussianKernelFun σ x ≤ 2 * σ ^ 2 / e` for `σ > 0`. -/
theorem sq_mul_gaussianKernelFun_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    x ^ 2 * gaussianKernelFun σ x ≤ 2 * σ ^ 2 / Real.exp 1 := by
  rw [gaussianKernelFun_def]
  let u : ℝ := x ^ 2 / (2 * σ ^ 2)
  have hu : u ≤ Real.exp (u - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (u - 1)
  have h2σ2 : 0 < 2 * σ ^ 2 := by positivity
  have hx2 : x ^ 2 = 2 * σ ^ 2 * u := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ h2σ2.ne']
  have hneg : -x ^ 2 / (2 * σ ^ 2) = -u := by
    dsimp only [u]
    ring
  rw [hneg]
  calc x ^ 2 * Real.exp (-u) = 2 * σ ^ 2 * (u * Real.exp (-u)) := by rw [hx2, mul_assoc]
    _ ≤ 2 * σ ^ 2 * (Real.exp (u - 1) * Real.exp (-u)) := by gcongr
    _ = 2 * σ ^ 2 * Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    _ = 2 * σ ^ 2 / Real.exp 1 := by rw [Real.exp_neg, div_eq_mul_inv]

/-- Sharp supremum `(⨆ x : ℝ, |x * gaussianKernelFun σ x|) = σ / √e` for `σ > 0`. -/
theorem iSup_abs_mul_gaussianKernelFun {σ : ℝ} (hσ : 0 < σ) :
    (⨆ x : ℝ, |x * gaussianKernelFun σ x|) = σ / √(Real.exp 1) := by
  refine le_antisymm (ciSup_le (abs_mul_gaussianKernelFun_le hσ)) ?_
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |x * gaussianKernelFun σ x|) :=
    ⟨σ / √(Real.exp 1), by rintro _ ⟨x, rfl⟩; exact abs_mul_gaussianKernelFun_le hσ x⟩
  calc σ / √(Real.exp 1) = |σ * gaussianKernelFun σ σ| := by
        rw [mul_gaussianKernelFun_self hσ, abs_of_pos (by positivity)]
    _ ≤ ⨆ x : ℝ, |x * gaussianKernelFun σ x| := le_ciSup hbdd σ

/-- Sharp supremum `(⨆ x : ℝ, x * gaussianKernelFun σ x) = σ / √e` for `σ > 0`. -/
theorem iSup_mul_gaussianKernelFun {σ : ℝ} (hσ : 0 < σ) :
    (⨆ x : ℝ, x * gaussianKernelFun σ x) = σ / √(Real.exp 1) := by
  refine le_antisymm
    (ciSup_le fun x ↦ (le_abs_self _).trans (abs_mul_gaussianKernelFun_le hσ x)) ?_
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ x * gaussianKernelFun σ x) :=
    ⟨σ / √(Real.exp 1), by
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (abs_mul_gaussianKernelFun_le hσ x)⟩
  calc σ / √(Real.exp 1) = σ * gaussianKernelFun σ σ := (mul_gaussianKernelFun_self hσ).symm
    _ ≤ ⨆ x : ℝ, x * gaussianKernelFun σ x := le_ciSup hbdd σ

/-- Sharp supremum `(⨆ x : ℝ, |x * gaussianKernelFun σ x - c|) = σ / √e + |c|` for `σ > 0`. -/
theorem iSup_abs_mul_gaussianKernelFun_sub {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (⨆ x : ℝ, |x * gaussianKernelFun σ x - c|) = σ / √(Real.exp 1) + |c| := by
  have h_upper (x : ℝ) : |x * gaussianKernelFun σ x - c| ≤ σ / √(Real.exp 1) + |c| := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (abs_mul_gaussianKernelFun_le hσ x) le_rfl
  refine le_antisymm (ciSup_le h_upper) ?_
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |x * gaussianKernelFun σ x - c|) :=
    ⟨σ / √(Real.exp 1) + |c|, by rintro _ ⟨x, rfl⟩; exact h_upper x⟩
  rcases le_or_gt 0 c with hc | hc
  · have h_neg : (-σ) * gaussianKernelFun σ (-σ) - c = -(σ / √(Real.exp 1) + c) := by
      rw [gaussianKernelFun_neg, neg_mul, mul_gaussianKernelFun_self hσ]
      ring
    have h_pos : 0 < σ / √(Real.exp 1) + c := add_pos_of_pos_of_nonneg (by positivity) hc
    calc σ / √(Real.exp 1) + |c| = |(-σ) * gaussianKernelFun σ (-σ) - c| := by
          rw [h_neg, abs_neg, abs_of_nonneg hc, abs_of_pos h_pos]
      _ ≤ ⨆ x : ℝ, |x * gaussianKernelFun σ x - c| := le_ciSup hbdd (-σ)
  · have h_pos : 0 < σ / √(Real.exp 1) + -c := add_pos (by positivity) (neg_pos.mpr hc)
    calc σ / √(Real.exp 1) + |c| = |σ * gaussianKernelFun σ σ - c| := by
          rw [mul_gaussianKernelFun_self hσ, abs_of_neg hc, sub_eq_add_neg, abs_of_pos h_pos]
      _ ≤ ⨆ x : ℝ, |x * gaussianKernelFun σ x - c| := le_ciSup hbdd σ

/-- Exact gross error sensitivity for the first Gaussian weak moment estimator under
`deriv m θ ≠ 0`. -/
theorem grossErrorSensitivity_gaussianKernel_one_eq {σ : ℝ} (hσ : 0 < σ) (m : ℝ → ℝ) (θ : ℝ)
    (hd : deriv m θ ≠ 0) :
    grossErrorSensitivity (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 m θ) =
      (σ / √(Real.exp 1) + |m θ|) / |deriv m θ| := by
  rw [grossErrorSensitivity_weakMomentInfluenceFun_eq (gaussianKernel σ hσ) 1 m θ hd]
  congr 1
  have h_eq : (fun x : ℝ ↦ |x ^ 1 * gaussianKernel σ hσ x - m θ|) =
      fun x : ℝ ↦ |x * gaussianKernelFun σ x - m θ| := by
    ext x
    simp [gaussianKernel_apply]
  rw [h_eq, iSup_abs_mul_gaussianKernelFun_sub hσ (m θ)]

/-! ### 5. Multi-Moment Weak GMM Influence Function and Erratum 3 (§4.4) -/

private lemma posDef_gram {K p : ℕ} {J : Matrix (Fin K) (Fin p) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (hJ : IsLocallyIdentifiableJacobian J) :
    (Jᵀ * W * J).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hW.conjTranspose_mul_mul_same hJ

private lemma posDef_one_fin_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.IsHermitian]) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  exact mul_self_pos.mpr hx0

private lemma weakMomentJacobian_mulVec_eq_fderiv {K p : ℕ}
    (m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ) (y v : EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    (weakMomentJacobian m y).mulVec (WithLp.ofLp v) k =
      fderiv ℝ (fun ϑ ↦ m ϑ k) y v := by
  have hv : v = ∑ r : Fin p, v r • EuclideanSpace.single r (1 : ℝ) := by
    ext r
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, weakMomentJacobian_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma continuousAt_weakMomentJacobian {K p : ℕ}
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hm_c1 : ContDiffAt ℝ 1 m θ) :
    ContinuousAt (weakMomentJacobian m) θ := by
  have hm_k_c1 : ∀ k : Fin K, ContDiffAt ℝ 1 (fun ϑ ↦ m ϑ k) θ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffAt.comp θ hm_c1
  have hof_cont : Continuous (Matrix.of : (Fin K → Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ) :=
    continuous_matrixOf.mpr continuous_id
  have hpi : ContinuousAt
      (fun ϑ (k : Fin K) (i : Fin p) ↦
        fderiv ℝ (fun y ↦ m y k) ϑ (EuclideanSpace.single i (1 : ℝ))) θ := by
    rw [continuousAt_pi]
    intro k
    rw [continuousAt_pi]
    intro i
    have hfcont : ContinuousAt (fderiv ℝ (fun ϑ ↦ m ϑ k)) θ :=
      (hm_k_c1 k).continuousAt_fderiv (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp hfcont
  exact hof_cont.continuousAt.comp hpi

private lemma exists_mvt_matrix_near {K p : ℕ}
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hm_c1 : ContDiffAt ℝ 1 m θ) :
    ∃ r : ℝ, 0 < r ∧ ∃ Jtilde : EuclideanSpace ℝ (Fin p) → Matrix (Fin K) (Fin p) ℝ,
      (∀ ϑ ∈ Metric.ball θ r, ∀ k : Fin K,
        m ϑ k - m θ k = (Jtilde ϑ).mulVec (WithLp.ofLp (ϑ - θ)) k) ∧
      Tendsto Jtilde (𝓝 θ) (𝓝 (weakMomentJacobian m θ)) := by
  have hmc : ∀ᶠ ϑ in 𝓝 θ, ContDiffAt ℝ 1 m ϑ :=
    hm_c1.eventually (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hmc
  have hm_diff_ball : ∀ ϑ ∈ Metric.ball θ r, DifferentiableAt ℝ m ϑ := fun ϑ hϑ ↦
    (hr_sub hϑ).differentiableAt (by simp)
  have hJ_cont : ContinuousAt (weakMomentJacobian m) θ :=
    continuousAt_weakMomentJacobian hm_c1
  have hmvt : ∀ ϑ ∈ Metric.ball θ r, ∀ k : Fin K, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      m ϑ k - m θ k =
        (weakMomentJacobian m (θ + s • (ϑ - θ))).mulVec (WithLp.ofLp (ϑ - θ)) k := by
    intro ϑ hϑ k
    let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ θ + s • (ϑ - θ)
    have hγ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball θ r := by
      intro s hs
      have hconv := convex_ball θ r
      have hcomb : γ s = (1 - s) • θ + s • ϑ := by
        dsimp only [γ]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hcomb]
      exact hconv (Metric.mem_ball_self hr_pos) hϑ (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ m (γ u) k) (fderiv ℝ (fun y ↦ m y k) (γ s) (ϑ - θ)) s := by
      intro s hs
      have hdiff_k : DifferentiableAt ℝ (fun y ↦ m y k) (γ s) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).differentiableAt).comp
          (γ s) (hm_diff_ball (γ s) (hγ_ball s hs))
      have hγ_s : HasDerivAt (fun u : ℝ ↦ θ + u • (ϑ - θ)) (0 + (1 : ℝ) • (ϑ - θ)) s :=
        (hasDerivAt_const s θ).add ((hasDerivAt_id s).smul_const (ϑ - θ))
      have hcomp := hdiff_k.hasFDerivAt.comp_hasDerivAt s hγ_s
      rw [zero_add, one_smul] at hcomp
      rw [hasDerivAt_iff_tendsto_slope]
      exact hasDerivAt_iff_tendsto_slope.mp hcomp
    have hg_cont : ContinuousOn (fun u ↦ m (γ u) k) (Set.Icc 0 1) := fun s hs ↦
      (hg_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ m (γ u) k)
      (fun u ↦ fderiv ℝ (fun y ↦ m y k) (γ u) (ϑ - θ)) zero_lt_one hg_cont
      (fun u hu ↦ hg_deriv u (Set.Ioo_subset_Icc_self hu))
    refine ⟨s, hs, ?_⟩
    simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    rw [weakMomentJacobian_mulVec_eq_fderiv, hslope]
  classical
  let sChoice : EuclideanSpace ℝ (Fin p) → Fin K → ℝ := fun ϑ k ↦
    if h : ϑ ∈ Metric.ball θ r then (hmvt ϑ h k).choose else 0
  let Jtilde : EuclideanSpace ℝ (Fin p) → Matrix (Fin K) (Fin p) ℝ := fun ϑ ↦
    Matrix.of fun k i ↦ weakMomentJacobian m (θ + sChoice ϑ k • (ϑ - θ)) k i
  refine ⟨r, hr_pos, Jtilde, ?_, ?_⟩
  · intro ϑ hϑ k
    have hmul := (hmvt ϑ hϑ k).choose_spec.2
    have hsc : sChoice ϑ k = (hmvt ϑ hϑ k).choose := by
      dsimp only [sChoice]
      split_ifs
      rfl
    simpa only [Jtilde, hsc, Matrix.mulVec, dotProduct, Matrix.of_apply] using hmul
  · have hof_cont : Continuous (Matrix.of : (Fin K → Fin p → ℝ) → Matrix (Fin K) (Fin p) ℝ) :=
      continuous_matrixOf.mpr continuous_id
    have hpi : Tendsto (fun ϑ (k : Fin K) (i : Fin p) ↦
        weakMomentJacobian m (θ + sChoice ϑ k • (ϑ - θ)) k i)
        (𝓝 θ) (𝓝 (fun k i ↦ weakMomentJacobian m θ k i)) := by
      rw [tendsto_pi_nhds]
      intro k
      rw [tendsto_pi_nhds]
      intro i
      have hpt : Tendsto (fun ϑ : EuclideanSpace ℝ (Fin p) ↦
          θ + sChoice ϑ k • (ϑ - θ)) (𝓝 θ) (𝓝 θ) := by
        have hsub : Tendsto (fun ϑ : EuclideanSpace ℝ (Fin p) ↦ ‖ϑ - θ‖) (𝓝 θ) (𝓝 0) := by
          simpa only [id_eq, sub_self, norm_zero] using
            ((tendsto_id (x := 𝓝 θ)).sub (tendsto_const_nhds (x := θ))).norm
        have hnorm : Tendsto (fun ϑ : EuclideanSpace ℝ (Fin p) ↦
            ‖(θ + sChoice ϑ k • (ϑ - θ)) - θ‖) (𝓝 θ) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hsub
          filter_upwards [Metric.ball_mem_nhds θ hr_pos] with ϑ hϑ
          have hs_mem : sChoice ϑ k ∈ Set.Ioo (0 : ℝ) 1 := by
            have hsc : sChoice ϑ k = (hmvt ϑ hϑ k).choose := by
              dsimp only [sChoice]
              split_ifs
              rfl
            rw [hsc]
            exact (hmvt ϑ hϑ k).choose_spec.1
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_mem.1.le,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_mem.1.le (norm_nonneg _))]
          exact mul_le_of_le_one_left (norm_nonneg _) hs_mem.2.le
        exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
      have hcoord : ContinuousAt (fun y ↦ weakMomentJacobian m y k i) θ :=
        ((continuous_id.matrix_elem k i).continuousAt).comp hJ_cont
      exact hcoord.tendsto.comp hpt
    exact (hof_cont.tendsto _).comp hpi

private lemma tendsto_matrix_mul_real {ι : Type*} {a b c : ℕ} {l : Filter ι}
    {M : ι → Matrix (Fin a) (Fin b) ℝ} {N : ι → Matrix (Fin b) (Fin c) ℝ}
    {M₀ : Matrix (Fin a) (Fin b) ℝ} {N₀ : Matrix (Fin b) (Fin c) ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun i ↦ M i * N i) l (𝓝 (M₀ * N₀)) := by
  have hof : Continuous (Matrix.of : (Fin a → Fin c → ℝ) → Matrix (Fin a) (Fin c) ℝ) :=
    continuous_matrixOf.mpr continuous_id
  have hpi : Tendsto (fun i (r : Fin a) (s : Fin c) ↦ (M i * N i) r s) l
      (𝓝 (fun r s ↦ (M₀ * N₀) r s)) := by
    rw [tendsto_pi_nhds]
    intro r
    rw [tendsto_pi_nhds]
    intro s
    simp only [Matrix.mul_apply]
    have hterm (k : Fin b) :
        Tendsto (fun i ↦ M i r k * N i k s) l (𝓝 (M₀ r k * N₀ k s)) :=
      (((continuous_id.matrix_elem r k).tendsto M₀).comp hM).mul
        (((continuous_id.matrix_elem k s).tendsto N₀).comp hN)
    induction (Finset.univ : Finset (Fin b)) using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert k t hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hterm k).add ih
  exact (hof.tendsto _).comp hpi

private lemma tendsto_matrix_transpose_real {ι : Type*} {a b : ℕ} {l : Filter ι}
    {M : ι → Matrix (Fin a) (Fin b) ℝ} {M₀ : Matrix (Fin a) (Fin b) ℝ}
    (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun i ↦ (M i)ᵀ) l (𝓝 M₀ᵀ) :=
  ((continuous_id.matrix_transpose).tendsto M₀).comp hM

/-- **Genuine Hampel Gâteaux derivation of Repaired Proposition 4.4**: under positive-definite
weighting `W`, local `C¹` smoothness of `m` at `θ`, full-column-rank Jacobian
`IsLocallyIdentifiableJacobian (weakMomentJacobian m θ)`, right-continuity of `T` along point
contamination at `x`, and the first-order GMM stationarity condition at `T F_ε` for small `ε > 0`,
the Hampel influence function of `T` equals
`weakGmmInfluenceFun (weakMomentJacobian m θ) W φ j (m θ) x`. -/
theorem hasHampelInfluenceFun_weakGmmEstimator {K p : ℕ}
    (P : Measure ℝ) [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    {θ : EuclideanSpace ℝ (Fin p)} {T : Measure ℝ → EuclideanSpace ℝ (Fin p)} (x : ℝ)
    (hT_P : T P = θ)
    (hm_P : m θ = fun k ↦ weakMoment P φ (j k))
    (hm_c1 : ContDiffAt ℝ 1 m θ)
    (hJ : IsLocallyIdentifiableJacobian (weakMomentJacobian m θ))
    (hT_cont : Tendsto (fun ε : ℝ ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) x))
      (𝓝[>] 0) (𝓝 θ))
    (hT_foc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((weakMomentJacobian m (T (contaminatedMeasure P (ENNReal.ofReal ε) x)))ᵀ * W).mulVec
        (fun k ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ (j k) -
          m (T (contaminatedMeasure P (ENNReal.ofReal ε) x)) k) = 0) :
    HasHampelInfluenceFun T P x
      (weakGmmInfluenceFun (weakMomentJacobian m θ) W φ j (m θ) x) := by
  let t : ℝ → EuclideanSpace ℝ (Fin p) :=
    fun ε ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) x)
  obtain ⟨r, hr_pos, Jtilde, hJtilde_eq, hJtilde_lim⟩ := exists_mvt_matrix_near hm_c1
  have hJ_cont : ContinuousAt (weakMomentJacobian m) θ :=
    continuousAt_weakMomentJacobian hm_c1
  have hJt_tendsto : Tendsto (fun ε : ℝ ↦ weakMomentJacobian m (t ε))
      (𝓝[>] 0) (𝓝 (weakMomentJacobian m θ)) :=
    hJ_cont.tendsto.comp hT_cont
  have hJtilde_tendsto : Tendsto (fun ε : ℝ ↦ Jtilde (t ε))
      (𝓝[>] 0) (𝓝 (weakMomentJacobian m θ)) :=
    hJtilde_lim.comp hT_cont
  have hA_tendsto : Tendsto
      (fun ε : ℝ ↦ (weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε))
      (𝓝[>] 0) (𝓝 ((weakMomentJacobian m θ)ᵀ * W * weakMomentJacobian m θ)) :=
    tendsto_matrix_mul_real
      (tendsto_matrix_mul_real (tendsto_matrix_transpose_real hJt_tendsto) tendsto_const_nhds)
      hJtilde_tendsto
  set A₀ : Matrix (Fin p) (Fin p) ℝ :=
    (weakMomentJacobian m θ)ᵀ * W * weakMomentJacobian m θ
  have hA₀_unit : IsUnit A₀.det :=
    (Matrix.isUnit_iff_isUnit_det A₀).mp (posDef_gram hW hJ).isUnit
  have hA_det_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsUnit ((weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε)).det := by
    have hdet_t : Tendsto (fun ε ↦ ((weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε)).det)
        (𝓝[>] 0) (𝓝 A₀.det) :=
      ((continuous_id.matrix_det).tendsto A₀).comp hA_tendsto
    filter_upwards [hdet_t.eventually_ne (isUnit_iff_ne_zero.mp hA₀_unit)] with ε hε
    exact isUnit_iff_ne_zero.mpr hε
  have hA_inv_tendsto : Tendsto
      (fun ε : ℝ ↦ ((weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε))⁻¹)
      (𝓝[>] 0) (𝓝 A₀⁻¹) := by
    have hinv_cont : ContinuousAt (Inv.inv : Matrix (Fin p) (Fin p) ℝ → _) A₀ := by
      refine continuousAt_matrix_inv A₀ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hA₀_unit)
    exact hinv_cont.tendsto.comp hA_tendsto
  have h_ev : (fun ε : ℝ ↦ ε⁻¹ • (t ε - T P)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ WithLp.toLp 2
        ((((weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε))⁻¹ *
            (weakMomentJacobian m (t ε))ᵀ * W).mulVec
          (WithLp.ofLp (weakGmmScore φ j (m θ) x))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hT_cont.eventually (Metric.ball_mem_nhds θ hr_pos),
      hT_foc, hA_det_ne] with ε hε hball hfoc hunit
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hdiff_eq : (fun k : Fin K ↦
        weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) x) φ (j k) - m (t ε) k) =
        ε • WithLp.ofLp (weakGmmScore φ j (m θ) x) -
          (Jtilde (t ε)).mulVec (WithLp.ofLp (t ε - θ)) := by
      ext k
      have hm_k : m θ k = weakMoment P φ (j k) := congr_fun hm_P k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weakGmmScore_apply]
      rw [weakMoment_contaminatedMeasure P φ (j k) hε.1.le hε.2.le x, ← hm_k,
        ← hJtilde_eq (t ε) hball k]
      ring
    rw [hdiff_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      sub_eq_zero] at hfoc
    set Aε : Matrix (Fin p) (Fin p) ℝ := (weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε)
    have hlin : Aε.mulVec (ε⁻¹ • WithLp.ofLp (t ε - θ)) =
        ((weakMomentJacobian m (t ε))ᵀ * W).mulVec (WithLp.ofLp (weakGmmScore φ j (m θ) x)) := by
      rw [Matrix.mulVec_smul, ← hfoc, smul_smul, inv_mul_cancel₀ hε0, one_smul]
    have hsol : ε⁻¹ • WithLp.ofLp (t ε - θ) =
        (Aε⁻¹ * (weakMomentJacobian m (t ε))ᵀ * W).mulVec
          (WithLp.ofLp (weakGmmScore φ j (m θ) x)) := by
      calc ε⁻¹ • WithLp.ofLp (t ε - θ)
          = (1 : Matrix (Fin p) (Fin p) ℝ).mulVec (ε⁻¹ • WithLp.ofLp (t ε - θ)) := by
              rw [Matrix.one_mulVec]
        _ = (Aε⁻¹ * Aε).mulVec (ε⁻¹ • WithLp.ofLp (t ε - θ)) := by
              rw [Matrix.nonsing_inv_mul _ hunit]
        _ = Aε⁻¹.mulVec (Aε.mulVec (ε⁻¹ • WithLp.ofLp (t ε - θ))) := by
              rw [Matrix.mulVec_mulVec]
        _ = Aε⁻¹.mulVec (((weakMomentJacobian m (t ε))ᵀ * W).mulVec
              (WithLp.ofLp (weakGmmScore φ j (m θ) x))) := by rw [hlin]
        _ = (Aε⁻¹ * ((weakMomentJacobian m (t ε))ᵀ * W)).mulVec
              (WithLp.ofLp (weakGmmScore φ j (m θ) x)) := by
              rw [Matrix.mulVec_mulVec]
        _ = (Aε⁻¹ * (weakMomentJacobian m (t ε))ᵀ * W).mulVec
              (WithLp.ofLp (weakGmmScore φ j (m θ) x)) := by
              rw [Matrix.mul_assoc]
    ext i
    rw [hT_P]
    exact congr_fun hsol i
  have hB_tendsto : Tendsto
      (fun ε : ℝ ↦
        ((weakMomentJacobian m (t ε))ᵀ * W * Jtilde (t ε))⁻¹ *
          (weakMomentJacobian m (t ε))ᵀ * W)
      (𝓝[>] 0) (𝓝 (A₀⁻¹ * (weakMomentJacobian m θ)ᵀ * W)) :=
    tendsto_matrix_mul_real
      (tendsto_matrix_mul_real hA_inv_tendsto (tendsto_matrix_transpose_real hJt_tendsto))
      tendsto_const_nhds
  have hmulVec_cont : Continuous (fun B : Matrix (Fin p) (Fin K) ℝ ↦
      WithLp.toLp 2 (B.mulVec (WithLp.ofLp (weakGmmScore φ j (m θ) x)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      (continuous_id.matrix_mulVec continuous_const)
  rw [hasHampelInfluenceFun_iff, weakGmmInfluenceFun_def]
  exact ((hmulVec_cont.tendsto _).comp hB_tendsto).congr' h_ev.symm

/-- Negating the Jacobian `J` negates the weak GMM influence function:
`((-J)ᵀ W (-J))⁻¹ (-J)ᵀ W Ψ = -((Jᵀ W J)⁻¹ Jᵀ W Ψ)`. -/
theorem weakGmmInfluenceFun_neg_jacobian {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    weakGmmInfluenceFun (-J) W φ j m x = -weakGmmInfluenceFun J W φ j m x := by
  ext i
  simp only [weakGmmInfluenceFun_apply, PiLp.neg_apply, Matrix.transpose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.neg_mulVec, Pi.neg_apply]

private lemma weakMomentJacobian_proj_fin_one (ϑ : EuclideanSpace ℝ (Fin 1)) :
    weakMomentJacobian (fun (θ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ θ 0) ϑ = 1 := by
  ext k r
  fin_cases k
  fin_cases r
  rw [weakMomentJacobian_apply]
  have hlin : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0 := rfl
  rw [hlin, ContinuousLinearMap.fderiv]
  simp

/-- **Erratum 3 (counterexample to the printed sign in Proposition 4.4)**: on `K = 1, p = 1`,
`W = 1`, `P = 𝒩(0, 1)`, `φ = φ₁`, `j = ![1]`, `m θ _ = θ 0`, `θ = 0`, `x = 1`, and the exact
functional `T F = EuclideanSpace.single 0 (weakMoment F φ₁ 1)`, the true Hampel influence function
equals `weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ₁ ![1] (m 0) 1`, which strictly differs
from the formula with negated Jacobian `-weakMomentJacobian m 0`. -/
theorem erratum_prop_GMM_IF_sign_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    let j : Fin 1 → ℕ := ![1]
    let m : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun θ _ ↦ θ 0
    let T : Measure ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun F ↦ EuclideanSpace.single 0 (weakMoment F φ 1)
    HasHampelInfluenceFun T P 1
        (weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1) ∧
      weakGmmInfluenceFun (-weakMomentJacobian m 0) 1 φ j (m 0) 1 ≠
        weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1 ∧
      ¬ HasHampelInfluenceFun T P 1
        (weakGmmInfluenceFun (-weakMomentJacobian m 0) 1 φ j (m 0) 1) := by
  intro P φ j m T
  have hm0 : weakMoment P φ 1 = 0 := weakMoment_gaussianReal_zero_one_one
  have hT_P : T P = 0 := by
    ext i
    fin_cases i
    change weakMoment P φ 1 = 0
    exact hm0
  have hm_P : m 0 = fun k ↦ weakMoment P φ (j k) := by
    ext k
    fin_cases k
    change (0 : ℝ) = weakMoment P φ 1
    exact hm0.symm
  have hm_c1 : ContDiffAt ℝ 1 m 0 := by
    rw [contDiffAt_pi]
    intro k
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt
  have hJ_eq : ∀ ϑ : EuclideanSpace ℝ (Fin 1), weakMomentJacobian m ϑ = 1 :=
    weakMomentJacobian_proj_fin_one
  have hJ_id : IsLocallyIdentifiableJacobian (weakMomentJacobian m 0) := by
    rw [hJ_eq 0, isLocallyIdentifiableJacobian_iff]
    intro u v huv
    simpa only [Matrix.one_mulVec] using huv
  have hT_cont : Tendsto (fun ε : ℝ ↦ T (contaminatedMeasure P (ENNReal.ofReal ε) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have hcoord : Tendsto (fun ε : ℝ ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) 1) φ 1)
        (𝓝[>] 0) (𝓝 0) := by
      have h_ev :
          (fun ε : ℝ ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) 1) φ 1) =ᶠ[𝓝[>] 0]
            fun ε : ℝ ↦ ε * φ 1 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        rw [weakMoment_contaminatedMeasure P φ 1 hε.1.le hε.2.le 1, hm0]
        ring
      have hlim : Tendsto (fun ε : ℝ ↦ ε * φ 1) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, zero_mul] using
          (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_const_nhds (x := φ 1))
      exact (hlim.mono_left nhdsWithin_le_nhds).congr' h_ev.symm
    have hsingle_cont : Continuous
        (fun c : ℝ ↦ EuclideanSpace.single (0 : Fin 1) c) := by
      have h_eq : (fun c : ℝ ↦ EuclideanSpace.single (0 : Fin 1) c) =
          fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c) := by
        ext c i
        fin_cases i
        simp
      rw [h_eq]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id)
    have h0_eq : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
      ext i
      fin_cases i
      simp
    have hcomp := (hsingle_cont.tendsto 0).comp hcoord
    rw [h0_eq] at hcomp
    exact hcomp
  have hT_foc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((weakMomentJacobian m (T (contaminatedMeasure P (ENNReal.ofReal ε) 1)))ᵀ * 1).mulVec
        (fun k ↦ weakMoment (contaminatedMeasure P (ENNReal.ofReal ε) 1) φ (j k) -
          m (T (contaminatedMeasure P (ENNReal.ofReal ε) 1)) k) = 0 := by
    refine Eventually.of_forall fun ε ↦ ?_
    ext k
    fin_cases k
    simp [hJ_eq, m, T, j]
  have hIF : HasHampelInfluenceFun T P 1
      (weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1) :=
    hasHampelInfluenceFun_weakGmmEstimator P φ j posDef_one_fin_one 1 hT_P hm_P hm_c1 hJ_id
      hT_cont hT_foc
  have hpos : 0 < weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1 0 := by
    simp [weakGmmInfluenceFun_apply, hJ_eq, m, j, φ, gaussianKernel_apply, gaussianKernelFun_pos]
  have hne : weakGmmInfluenceFun (-weakMomentJacobian m 0) 1 φ j (m 0) 1 ≠
      weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1 := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [weakGmmInfluenceFun_neg_jacobian, PiLp.neg_apply] at h0
    linarith
  exact ⟨hIF, hne, fun hbad ↦ hne (hIF.unique hbad).symm⟩

/-- Explicit finite Euclidean-norm upper bound on `weakGmmInfluenceFun J W φ j m`. -/
def weakGmmInfluenceFunBound {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) : ℝ :=
  √(∑ i : Fin p,
    (∑ k : Fin K, |((Jᵀ * W * J)⁻¹ * Jᵀ * W) i k| *
      (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|)) ^ 2)

theorem weakGmmInfluenceFunBound_def {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    weakGmmInfluenceFunBound J W φ j m =
      √(∑ i : Fin p,
        (∑ k : Fin K, |((Jᵀ * W * J)⁻¹ * Jᵀ * W) i k| *
          (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|)) ^ 2) := by
  rfl

private lemma abs_toLp_mulVec_weakGmmScore_apply_le {K p : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) (i : Fin p) :
    |(B.mulVec (WithLp.ofLp (weakGmmScore φ j m x))) i| ≤
      ∑ k : Fin K, |B i k| *
        (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_weakMomentScore_le φ (j k) (m k) x) (abs_nonneg _)

/-- Coordinatewise uniform bound on `weakGmmInfluenceFun J W φ j m x`. -/
theorem abs_weakGmmInfluenceFun_apply_le {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ)
    (x : ℝ) (i : Fin p) :
    |weakGmmInfluenceFun J W φ j m x i| ≤
      ∑ k : Fin K, |((Jᵀ * W * J)⁻¹ * Jᵀ * W) i k| *
        (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|) :=
  abs_toLp_mulVec_weakGmmScore_apply_le ((Jᵀ * W * J)⁻¹ * Jᵀ * W) φ j m x i

/-- Uniform Euclidean norm bound on `weakGmmInfluenceFun J W φ j m x`. -/
theorem norm_weakGmmInfluenceFun_le {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    ‖weakGmmInfluenceFun J W φ j m x‖ ≤ weakGmmInfluenceFunBound J W φ j m := by
  rw [EuclideanSpace.norm_eq, weakGmmInfluenceFunBound]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_weakGmmInfluenceFun_apply_le J W φ j m x i) 2

/-- **Proposition 4.4 (`B`-robustness of the weak GMM influence function)** under positive-definite
weighting `W` and full-column-rank Jacobian `J`. -/
theorem isBRobust_weakGmmInfluenceFun {K p : ℕ} {J : Matrix (Fin K) (Fin p) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (hJ : IsLocallyIdentifiableJacobian J)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    IsBRobust (weakGmmInfluenceFun J W φ j m) := by
  let u : (Matrix (Fin p) (Fin p) ℝ)ˣ := (posDef_gram hW hJ).isUnit.unit
  have hu_inv : (Jᵀ * W * J)⁻¹ = (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.inv_eq_right_inv (by
      change (Jᵀ * W * J) * (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) = 1
      have hu_eq : (↑u : Matrix (Fin p) (Fin p) ℝ) = Jᵀ * W * J :=
        (posDef_gram hW hJ).isUnit.unit_spec
      rw [← hu_eq, Units.mul_inv])
  refine ⟨√(∑ i : Fin p,
    (∑ k : Fin K, |((↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) * Jᵀ * W) i k| *
      (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|)) ^ 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [weakGmmInfluenceFunBound_def, hu_inv] using norm_weakGmmInfluenceFun_le J W φ j m x

/-- **Proposition 4.4 (Finite gross error sensitivity bound for the weak GMM estimator)** under
positive-definite weighting `W` and full-column-rank Jacobian `J`. -/
theorem grossErrorSensitivity_weakGmmInfluenceFun_le {K p : ℕ} {J : Matrix (Fin K) (Fin p) ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (hJ : IsLocallyIdentifiableJacobian J)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    grossErrorSensitivity (weakGmmInfluenceFun J W φ j m) ≤
      weakGmmInfluenceFunBound J W φ j m := by
  let u : (Matrix (Fin p) (Fin p) ℝ)ˣ := (posDef_gram hW hJ).isUnit.unit
  have hu_inv : (Jᵀ * W * J)⁻¹ = (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.inv_eq_right_inv (by
      change (Jᵀ * W * J) * (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) = 1
      have hu_eq : (↑u : Matrix (Fin p) (Fin p) ℝ) = Jᵀ * W * J :=
        (posDef_gram hW hJ).isUnit.unit_spec
      rw [← hu_eq, Units.mul_inv])
  rw [grossErrorSensitivity_def]
  refine ciSup_le fun x ↦ ?_
  have hnorm := norm_weakGmmInfluenceFun_le J W φ j m x
  rw [weakGmmInfluenceFun_def, weakGmmInfluenceFunBound_def, hu_inv] at hnorm ⊢
  exact hnorm

/-- **Redescending character of the multi-moment weak GMM influence function**: as `|x| → ∞`,
`weakGmmInfluenceFun J W φ j m x` converges to `(Jᵀ W J)⁻¹ Jᵀ W (-m)`. -/
theorem tendsto_weakGmmInfluenceFun_cocompact {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    Tendsto (weakGmmInfluenceFun J W φ j m) (cocompact ℝ)
      (𝓝 (WithLp.toLp 2 (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (-m)))) := by
  let L : (Fin K → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun v ↦ WithLp.toLp 2 (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec v)
  have hL : Continuous L := by
    unfold L Matrix.mulVec dotProduct
    fun_prop
  have h_score : Tendsto (fun (x : ℝ) (k : Fin K) ↦ weakMomentScore φ (j k) (m k) x)
      (cocompact ℝ) (𝓝 (-m)) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_weakMomentScore_cocompact φ (j k) (m k)
  exact (hL.tendsto (-m)).comp h_score

/-- **Scalar just-identified specialization of the weak GMM influence function**: when `K = p = 1`,
`J 0 0 = deriv m θ ≠ 0`, and `W 0 0 ≠ 0`, `weakGmmInfluenceFun` reduces to
`weakMomentInfluenceFun`. -/
theorem weakGmmInfluenceFun_fin_one_eq_weakMomentInfluenceFun
    (J W : Matrix (Fin 1) (Fin 1) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin 1 → ℕ) (m : ℝ → ℝ) (θ x : ℝ)
    (hJ : J 0 0 = deriv m θ) (hd : deriv m θ ≠ 0) (hW : W 0 0 ≠ 0) :
    weakGmmInfluenceFun J W φ j (fun _ ↦ m θ) x 0 = weakMomentInfluenceFun φ (j 0) m θ x := by
  simp only [weakGmmInfluenceFun_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv',
    weakGmmScore_apply, weakMomentInfluenceFun_apply, hJ]
  field_simp

/-! ### 6. Concrete Intended-Domain Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity witness on `gaussianReal 0 1` and the unit-bandwidth
Gaussian kernel `gaussianKernel 1 zero_lt_one`, jointly instantiating `HasHampelInfluenceFun`,
`IsBRobust`, sharp gross error sensitivity `1 / √e`, and `weakGmmInfluenceFun`. -/
theorem nonvacuity_gaussianKernel_robustness :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    let T : Measure ℝ → ℝ := fun F ↦ weakMoment F φ 1
    let j : Fin 1 → ℕ := ![1]
    let m : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun θ _ ↦ θ 0
    IsPositiveSchwartzKernel φ ∧
      HasHampelInfluenceFun T P 1 (weakMomentInfluenceFun φ 1 id 0 1) ∧
      IsBRobust (weakMomentInfluenceFun φ 1 id 0) ∧
      grossErrorSensitivity (weakMomentInfluenceFun φ 1 id 0) = 1 / √(Real.exp 1) ∧
      IsBRobust (weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0)) ∧
      weakGmmInfluenceFun (weakMomentJacobian m 0) 1 φ j (m 0) 1 0 =
        weakMomentInfluenceFun φ 1 id 0 1 := by
  intro P φ T j m
  have hce1 := erratum_prop_IF_sign_counterexample
  have hd : deriv (id : ℝ → ℝ) 0 ≠ 0 := by
    rw [deriv_id]
    exact one_ne_zero
  have hJ0 : weakMomentJacobian m 0 = 1 := weakMomentJacobian_proj_fin_one 0
  have hJ_id : IsLocallyIdentifiableJacobian (weakMomentJacobian m 0) := by
    rw [hJ0, isLocallyIdentifiableJacobian_iff]
    intro u v huv
    simpa only [Matrix.one_mulVec] using huv
  refine ⟨isPositiveSchwartzKernel_gaussianKernel 1 zero_lt_one, hce1.1,
    isBRobust_weakMomentInfluenceFun φ 1 id 0 hd, ?_,
    isBRobust_weakGmmInfluenceFun posDef_one_fin_one hJ_id φ j (m 0), ?_⟩
  · rw [grossErrorSensitivity_gaussianKernel_one_eq zero_lt_one id 0 hd, deriv_id, id_eq,
      abs_zero, add_zero, abs_one, div_one]
  · have hJ00 : weakMomentJacobian m 0 0 0 = deriv (id : ℝ → ℝ) 0 := by
      rw [hJ0, deriv_id]
      simp
    have hm0_eq : m 0 = fun _ : Fin 1 ↦ id (0 : ℝ) := rfl
    rw [hm0_eq]
    simpa only [j, Matrix.cons_val_zero] using
      weakGmmInfluenceFun_fin_one_eq_weakMomentInfluenceFun
        (weakMomentJacobian m 0) 1 φ j id 0 1 hJ00 hd (by simp)

end Papers.arxiv_2604_23619

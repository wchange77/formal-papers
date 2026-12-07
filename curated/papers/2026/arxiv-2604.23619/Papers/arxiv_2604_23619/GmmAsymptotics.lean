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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Papers.arxiv_2604_23619.WeakModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Weak Moment Estimators and Multivariate GMM Asymptotics

Formalization of Section 3.1 and Appendix A of R. Labouriau,
*"Weak Moment Methods for Statistical Inference: with an Application to Robust Estimation"*
(`arXiv:2604.23619v1`), under standard Lean axioms.

## Source correspondence

* **Section 3.1 &
  Appendix A**: weak GMM objective and Conditions 1–4 (global/local
  identification, uniform LLN, covariance matrix and full multivariate CLT, differentiation under
  the integral sign), Proposition 3.1 (strong consistency, full multivariate asymptotic normality
  of actual GMM minimizers, and Loewner optimality of $W = S^{-1}$), together with a concrete
  Gaussian non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology NNReal ENNReal SchwartzMap Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_23619

private lemma isProb_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X P μ) :
    IsProbabilityMeasure P :=
  ⟨by rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private lemma symm_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : Mᵀ = M := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.isHermitian

/-! ### 1. Weak GMM Objective and Appendix A Conditions 1–4 -/

/-- The empirical weak GMM moment-discrepancy vector `g_n(m) = (m̂_{j_k}^{(φ)} - m_k)_{k < K}`. -/
def empWeakGmmDiscrepancy {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ)
    (n : ℕ) (X : ℕ → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ empWeakMoment φ (j k) n X - m k

theorem empWeakGmmDiscrepancy_def {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ)
    (n : ℕ) (X : ℕ → ℝ) :
    empWeakGmmDiscrepancy φ j m n X = WithLp.toLp 2 fun k ↦ empWeakMoment φ (j k) n X - m k := by
  rfl

@[simp, grind =]
theorem empWeakGmmDiscrepancy_apply {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ)
    (n : ℕ) (X : ℕ → ℝ) (k : Fin K) :
    empWeakGmmDiscrepancy φ j m n X k = empWeakMoment φ (j k) n X - m k := by rfl

/-- For `1 ≤ n`, the empirical weak GMM discrepancy equals the mean of `weakGmmScore`. -/
theorem empWeakGmmDiscrepancy_eq_mean_weakGmmScore {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) {n : ℕ} (hn : 1 ≤ n) (X : ℕ → ℝ) :
    empWeakGmmDiscrepancy φ j m n X =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, weakGmmScore φ j m (X i) := by
  ext k
  simp only [empWeakGmmDiscrepancy_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    weakGmmScore_apply, empWeakMoment_def, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_sub]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- The population weak GMM moment-discrepancy vector
`g(m) = ({}^{(φ)}m_{j_k}(P) - m_k)_{k < K}`. -/
def popWeakGmmDiscrepancy {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ weakMoment P φ (j k) - m k

theorem popWeakGmmDiscrepancy_def {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) :
    popWeakGmmDiscrepancy P φ j m = WithLp.toLp 2 fun k ↦ weakMoment P φ (j k) - m k := by rfl

@[simp, grind =]
theorem popWeakGmmDiscrepancy_apply {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) (k : Fin K) :
    popWeakGmmDiscrepancy P φ j m k = weakMoment P φ (j k) - m k := by rfl

/-- Under a probability measure `P`, the expectation of `weakGmmScore` equals
`popWeakGmmDiscrepancy`. -/
theorem integral_weakGmmScore_apply {K : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (k : Fin K) :
    ∫ x, weakGmmScore φ j m x k ∂P = popWeakGmmDiscrepancy P φ j m k := by
  simp only [weakGmmScore_apply, popWeakGmmDiscrepancy_apply, weakMoment_def]
  rw [integral_sub (integrable_pow_mul_schwartz P φ (j k)) (integrable_const (m k)),
    integral_const, probReal_univ, one_smul]

/-- The quadratic form `v ↦ vᵀ W v` on `EuclideanSpace ℝ (Fin K)`. -/
def gmmQuadForm {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin K)) : ℝ :=
  dotProduct (WithLp.ofLp v) (W.mulVec (WithLp.ofLp v))

theorem gmmQuadForm_def {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    gmmQuadForm W v = dotProduct (WithLp.ofLp v) (W.mulVec (WithLp.ofLp v)) := by rfl

@[simp, grind =]
theorem gmmQuadForm_zero {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) : gmmQuadForm W 0 = 0 := by
  simp [gmmQuadForm_def]

@[fun_prop]
theorem continuous_gmmQuadForm {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) :
    Continuous (gmmQuadForm W) := by
  have h : gmmQuadForm W = fun v ↦ ∑ a : Fin K, v a * ∑ b : Fin K, W a b * v b := by
    ext v; simp [gmmQuadForm_def, dotProduct, Matrix.mulVec]
  rw [h]; fun_prop

/-- The empirical weak GMM criterion `Q_n(m) = g_n(m)ᵀ W g_n(m)`. -/
def empWeakGmmObjective {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ))
    (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) : ℝ :=
  gmmQuadForm W (empWeakGmmDiscrepancy φ j m n X)

theorem empWeakGmmObjective_def {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ))
    (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakGmmObjective W φ j m n X = gmmQuadForm W (empWeakGmmDiscrepancy φ j m n X) := by rfl

/-- The population weak GMM criterion `Q(m) = g(m)ᵀ W g(m)`. -/
def popWeakGmmObjective {K : ℕ} (P : Measure ℝ) (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ))
    (j : Fin K → ℕ) (m : Fin K → ℝ) : ℝ :=
  gmmQuadForm W (popWeakGmmDiscrepancy P φ j m)

theorem popWeakGmmObjective_def {K : ℕ} (P : Measure ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    popWeakGmmObjective P W φ j m = gmmQuadForm W (popWeakGmmDiscrepancy P φ j m) := by rfl

/-- Exact-match characterization: `empWeakGmmDiscrepancy` vanishes iff all moments match. -/
theorem empWeakGmmDiscrepancy_eq_zero_iff {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakGmmDiscrepancy φ j m n X = 0 ↔ ∀ k : Fin K, empWeakMoment φ (j k) n X = m k := by
  rw [PiLp.ext_iff]; simp [sub_eq_zero]

/-- When `m̂_{j_k}^{(φ)} = m_k` for all `k`, the empirical weak GMM objective vanishes. -/
theorem empWeakGmmObjective_eq_zero_of_match {K : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ)
    (hmatch : ∀ k : Fin K, empWeakMoment φ (j k) n X = m k) :
    empWeakGmmObjective W φ j m n X = 0 := by
  rw [empWeakGmmObjective_def, (empWeakGmmDiscrepancy_eq_zero_iff φ j m n X).mpr hmatch,
    gmmQuadForm_zero]

/-! ### 2. Condition 1 — Global and Local Identification -/

theorem gmmQuadForm_nonneg {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosSemidef)
    (v : EuclideanSpace ℝ (Fin K)) : 0 ≤ gmmQuadForm W v := by
  simpa [gmmQuadForm_def] using hW.dotProduct_mulVec_nonneg (WithLp.ofLp v)

theorem gmmQuadForm_pos {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    {v : EuclideanSpace ℝ (Fin K)} (hv : v ≠ 0) : 0 < gmmQuadForm W v := by
  simpa [gmmQuadForm_def] using hW.dotProduct_mulVec_pos fun h ↦ hv (WithLp.ofLp_injective 2 h)

theorem gmmQuadForm_eq_zero_iff {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    (v : EuclideanSpace ℝ (Fin K)) : gmmQuadForm W v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by_contra fun hv ↦ (gmmQuadForm_pos hW hv).ne' h, fun h ↦ by simp [h]⟩

theorem popWeakGmmObjective_nonneg {K : ℕ} (P : Measure ℝ) {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosSemidef) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    0 ≤ popWeakGmmObjective P W φ j m := gmmQuadForm_nonneg hW _

theorem empWeakGmmObjective_nonneg {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosSemidef) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    0 ≤ empWeakGmmObjective W φ j m n X := gmmQuadForm_nonneg hW _

theorem popWeakGmmDiscrepancy_self {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    popWeakGmmDiscrepancy P φ j (fun k ↦ weakMoment P φ (j k)) = 0 := by ext k; simp

theorem popWeakGmmObjective_self {K : ℕ} (P : Measure ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    popWeakGmmObjective P W φ j (fun k ↦ weakMoment P φ (j k)) = 0 := by
  rw [popWeakGmmObjective_def, popWeakGmmDiscrepancy_self, gmmQuadForm_zero]

/-- Global identification: under finite weak-moment identifiability and `W.PosDef`,
`Q(m θ) = 0 ↔ θ = θ₀`. -/
theorem popWeakGmmObjective_eq_zero_iff {Θ : Type*} {K : ℕ} (P : Measure ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    {m : Θ → Fin K → ℝ} {Θ_set : Set Θ} (hid : IsFiniteWeakMomentIdentifiableOn m Θ_set)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ_set) (hm₀ : m θ₀ = fun k ↦ weakMoment P φ (j k))
    {θ : Θ} (hθ : θ ∈ Θ_set) : popWeakGmmObjective P W φ j (m θ) = 0 ↔ θ = θ₀ := by
  rw [popWeakGmmObjective_def, gmmQuadForm_eq_zero_iff hW]
  refine ⟨fun h ↦ hid hθ hθ₀ (funext fun k ↦ ?_),
    fun h ↦ by rw [h, hm₀, popWeakGmmDiscrepancy_self]⟩
  have hk : popWeakGmmDiscrepancy P φ j (m θ) k = 0 := by rw [h]; rfl
  rw [popWeakGmmDiscrepancy_apply, sub_eq_zero] at hk; rw [hm₀]; exact hk.symm

/-- Strict positivity of the population GMM objective away from the true parameter `θ₀`. -/
theorem popWeakGmmObjective_pos_of_ne {Θ : Type*} {K : ℕ} (P : Measure ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    {m : Θ → Fin K → ℝ} {Θ_set : Set Θ} (hid : IsFiniteWeakMomentIdentifiableOn m Θ_set)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ Θ_set) (hm₀ : m θ₀ = fun k ↦ weakMoment P φ (j k))
    {θ : Θ} (hθ : θ ∈ Θ_set) (hne : θ ≠ θ₀) : 0 < popWeakGmmObjective P W φ j (m θ) :=
  lt_of_le_of_ne (popWeakGmmObjective_nonneg P hW.posSemidef φ j (m θ))
    (fun h ↦ hne ((popWeakGmmObjective_eq_zero_iff P hW φ j hid hθ₀ hm₀ hθ).mp h.symm))

/-- Local full-rank identification: `Gᵀ * W * G` is positive definite when `W.PosDef` and `G` has
full column rank. -/
theorem posDef_transpose_mul_self_of_isLocallyIdentifiableJacobian {K p : ℕ}
    {G : Matrix (Fin K) (Fin p) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosDef) (hG : IsLocallyIdentifiableJacobian G) : (Gᵀ * W * G).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hW.conjTranspose_mul_mul_same hG

theorem isUnit_det_transpose_mul_self_of_isLocallyIdentifiableJacobian {K p : ℕ}
    {G : Matrix (Fin K) (Fin p) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosDef) (hG : IsLocallyIdentifiableJacobian G) : IsUnit (Gᵀ * W * G).det :=
  (isUnit_iff_isUnit_det _).mp
    (posDef_transpose_mul_self_of_isLocallyIdentifiableJacobian hW hG).isUnit

theorem nonsing_inv_mul_transpose_mul_self_of_isLocallyIdentifiableJacobian {K p : ℕ}
    {G : Matrix (Fin K) (Fin p) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosDef) (hG : IsLocallyIdentifiableJacobian G) :
    (Gᵀ * W * G)⁻¹ * (Gᵀ * W * G) = 1 :=
  nonsing_inv_mul _ (isUnit_det_transpose_mul_self_of_isLocallyIdentifiableJacobian hW hG)

theorem mul_nonsing_inv_transpose_mul_self_of_isLocallyIdentifiableJacobian {K p : ℕ}
    {G : Matrix (Fin K) (Fin p) ℝ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosDef) (hG : IsLocallyIdentifiableJacobian G) :
    (Gᵀ * W * G) * (Gᵀ * W * G)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_det_transpose_mul_self_of_isLocallyIdentifiableJacobian hW hG)

/-! ### 3. Condition 2 — Pointwise `L²` Bound and Uniform Law of Large Numbers -/

/-- Pointwise coordinate bound on the weak GMM score vector. -/
theorem abs_weakGmmScore_apply_le {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ)
    (x : ℝ) (k : Fin K) :
    |weakGmmScore φ j m x k| ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k| := by
  rw [weakGmmScore_apply, sub_eq_add_neg]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
  exact add_le_add (abs_pow_mul_schwartz_le_seminorm φ (j k) x) le_rfl

/-- Uniform Euclidean norm bound on the weak GMM score vector. -/
theorem norm_weakGmmScore_le {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    ‖weakGmmScore φ j m x‖ ≤
      √(∑ k : Fin K, (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |m k|) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_weakGmmScore_apply_le φ j m x k) 2

/-- Unconditional square-integrability of the weak GMM score vector for any finite measure `P`. -/
theorem integrable_norm_sq_weakGmmScore {K : ℕ} (P : Measure ℝ) [IsFiniteMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) :
    Integrable (fun x ↦ ‖weakGmmScore φ j m x‖ ^ 2) P := by
  have h : (fun x ↦ ‖weakGmmScore φ j m x‖ ^ 2) =
      fun x ↦ ∑ k : Fin K, (x ^ (j k) * φ x - m k) ^ 2 :=
    funext fun x ↦ by simp [EuclideanSpace.real_norm_sq_eq]
  rw [h]; exact integrable_finsetSum _ fun k _ ↦
    ((memLp_two_pow_mul_schwartz P φ (j k)).sub (memLp_const (m k))).integrable_sq

@[fun_prop]
theorem continuous_popWeakGmmDiscrepancy {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    Continuous (popWeakGmmDiscrepancy P φ j) := by
  have h : popWeakGmmDiscrepancy P φ j =
      fun m ↦ WithLp.toLp 2 fun k ↦ weakMoment P φ (j k) - m k :=
    funext fun m ↦ popWeakGmmDiscrepancy_def P φ j m
  rw [h]; fun_prop

theorem empWeakGmmDiscrepancy_sub_popWeakGmmDiscrepancy_apply {K : ℕ} (P : Measure ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) (k : Fin K) :
    (empWeakGmmDiscrepancy φ j m n X - popWeakGmmDiscrepancy P φ j m) k =
      empWeakMoment φ (j k) n X - weakMoment P φ (j k) := by simp

theorem empWeakGmmDiscrepancy_sub_popWeakGmmDiscrepancy {K : ℕ} (P : Measure ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakGmmDiscrepancy φ j m n X - popWeakGmmDiscrepancy P φ j m =
      empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n X := by ext k; simp

theorem empWeakGmmDiscrepancy_eq_popWeakGmmDiscrepancy_add {K : ℕ} (P : Measure ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakGmmDiscrepancy φ j m n X =
      popWeakGmmDiscrepancy P φ j m +
        empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n X := by
  rw [← empWeakGmmDiscrepancy_sub_popWeakGmmDiscrepancy, add_sub_cancel]

/-- Almost sure convergence of the empirical weak GMM discrepancy at the true moment vector. -/
theorem ae_tendsto_empWeakGmmDiscrepancy_true {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))
      atTop (𝓝 0) := by
  filter_upwards [eventually_all.mpr fun k ↦ ae_tendsto_empWeakMoment hindep hX φ (j k)] with ω hω
  have hpi : Tendsto (fun n (k : Fin K) ↦
      empWeakMoment φ (j k) n (fun i ↦ X i ω) - weakMoment P φ (j k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k ↦ by
      simpa only [Pi.zero_apply, sub_self] using
        (hω k).sub (tendsto_const_nhds (x := weakMoment P φ (j k)))
  have h0 : WithLp.toLp 2 (0 : Fin K → ℝ) = 0 := by ext k; rfl
  simpa only [Function.comp_def, empWeakGmmDiscrepancy_def, h0] using
    ((PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).tendsto 0).comp hpi

/-- Uniform Law of Large Numbers for the weak GMM discrepancy vector over an arbitrary set `Θ`. -/
theorem ae_tendsto_sup_norm_empWeakGmmDiscrepancy_sub {Θ Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Θ → Fin K → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ⨆ θ : Θ,
      ‖empWeakGmmDiscrepancy φ j (m θ) n (fun i ↦ X i ω) - popWeakGmmDiscrepancy P φ j (m θ)‖)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_empWeakGmmDiscrepancy_true hindep hX φ j] with ω hω
  simp_rw [empWeakGmmDiscrepancy_sub_popWeakGmmDiscrepancy P]
  by_cases hΘ : Nonempty Θ
  · simp_rw [ciSup_const]; simpa only [norm_zero] using hω.norm
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ; simp

/-- Almost sure convergence of the empirical weak GMM objective to its population counterpart. -/
theorem ae_tendsto_empWeakGmmObjective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Measure ℝ}
    (W : Matrix (Fin K) (Fin K) ℝ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : Fin K → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empWeakGmmObjective W φ j m n (fun i ↦ X i ω))
      atTop (𝓝 (popWeakGmmObjective P W φ j m)) := by
  filter_upwards [ae_tendsto_empWeakGmmDiscrepancy_true hindep hX φ j] with ω hω
  have h_eq : (fun n ↦ empWeakGmmObjective W φ j m n (fun i ↦ X i ω)) =
      fun n ↦ gmmQuadForm W (popWeakGmmDiscrepancy P φ j m +
        empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)) :=
    funext fun n ↦ by
      rw [empWeakGmmObjective_def, empWeakGmmDiscrepancy_eq_popWeakGmmDiscrepancy_add P]
  rw [h_eq, popWeakGmmObjective_def]
  exact ((continuous_gmmQuadForm W).tendsto _).comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hω)

/-! ### 4. Condition 3 — Covariance Matrix and Multivariate Central Limit Theorem -/

/-- Integral representation of the weak moment covariance matrix. -/
theorem weakMomentCovMatrix_apply_eq_integral {K : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (a b : Fin K) :
    weakMomentCovMatrix P φ j a b =
      ∫ x, weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x a *
        weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x b ∂P := by
  have hab := integrable_pow_mul_schwartz P (schwartzSq φ) (j a + j b)
  have ha := (integrable_pow_mul_schwartz P φ (j a)).const_mul (weakMoment P φ (j b))
  have hb := (integrable_pow_mul_schwartz P φ (j b)).const_mul (weakMoment P φ (j a))
  have h_exp : (fun x ↦ weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x a *
      weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x b) =
      fun x ↦ (x ^ (j a + j b) * schwartzSq φ x - weakMoment P φ (j b) * (x ^ (j a) * φ x) -
        weakMoment P φ (j a) * (x ^ (j b) * φ x)) +
        weakMoment P φ (j a) * weakMoment P φ (j b) := by
    ext x; simp only [weakGmmScore_apply, schwartzSq_apply, pow_add]; ring
  rw [h_exp, integral_add ((hab.sub' ha).sub' hb) (integrable_const _),
    integral_sub (hab.sub' ha) hb, integral_sub hab ha, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, weakMomentCovMatrix_apply]
  change _ = (weakMoment P (schwartzSq φ) (j a + j b) -
    weakMoment P φ (j b) * weakMoment P φ (j a) - weakMoment P φ (j a) * weakMoment P φ (j b) +
    weakMoment P φ (j a) * weakMoment P φ (j b))
  ring

/-- Quadratic form `cᵀ S c` of `weakMomentCovMatrix P φ j` as a second moment. -/
theorem dotProduct_mulVec_weakMomentCovMatrix_eq_integral_sq {K : ℕ} (P : Measure ℝ)
    [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (c : Fin K → ℝ) :
    dotProduct c ((weakMomentCovMatrix P φ j).mulVec c) =
      ∫ x, (∑ k : Fin K, c k * weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x k) ^ 2 ∂P := by
  let g : Fin K → ℝ → ℝ := fun k x ↦ weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x k
  have hg (k : Fin K) : MemLp (g k) 2 P :=
    (memLp_two_pow_mul_schwartz P φ (j k)).sub (memLp_const _)
  have hint (a b : Fin K) : Integrable (fun x ↦ c a * c b * (g a x * g b x)) P :=
    ((hg a).integrable_mul (hg b)).const_mul (c a * c b)
  have hsq : (fun x ↦ (∑ k : Fin K, c k * g k x) ^ 2) =
      fun x ↦ ∑ a : Fin K, ∑ b : Fin K, c a * c b * (g a x * g b x) := by
    ext x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, ← weakMomentCovMatrix_apply_eq_integral P φ j a b]; ring

/-- The weak moment covariance matrix `weakMomentCovMatrix P φ j` is positive semidefinite. -/
theorem posSemidef_weakMomentCovMatrix {K : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) : (weakMomentCovMatrix P φ j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (weakMomentCovMatrix_transpose P φ j)
    fun c ↦ ?_
  rw [star_trivial, dotProduct_mulVec_weakMomentCovMatrix_eq_integral_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Cramér–Wold directional projection CLT for the empirical weak GMM discrepancy vector. -/
theorem tendstoInDistribution_sqrt_mul_dotProduct_empWeakGmmDiscrepancy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {K : ℕ} {P : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (c : Fin K → ℝ)
    (hZ : HasLaw Z (gaussianReal 0
      (dotProduct c ((weakMomentCovMatrix P φ j).mulVec c)).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        dotProduct c (WithLp.ofLp
          (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))))
      atTop Z (fun _ ↦ μ) μ' := by
  have : IsProbabilityMeasure P := isProb_of_hasLaw (hX 0)
  let ψ_c : ℝ → ℝ := fun x ↦ ∑ k : Fin K, c k * x ^ (j k)
  have hψ_c : ψ_c.HasTemperateGrowth := by unfold ψ_c; fun_prop
  have h_mean : measureWeakExpectation P φ ψ_c = ∑ k : Fin K, c k * weakMoment P φ (j k) := by
    simp_rw [measureWeakExpectation_def, weakMoment_def]
    have h_eq : (fun x ↦ ψ_c x * φ x) = fun x ↦ ∑ k : Fin K, c k * (x ^ (j k) * φ x) := by
      ext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    rw [h_eq, integral_finsetSum _ fun k _ ↦ (integrable_pow_mul_schwartz P φ (j k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h_var : dotProduct c ((weakMomentCovMatrix P φ j).mulVec c) =
      measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ_c x ^ 2) -
        (measureWeakExpectation P φ ψ_c) ^ 2 := by
    rw [← integral_sq_sub_measureWeakExpectation P φ hψ_c,
      dotProduct_mulVec_weakMomentCovMatrix_eq_integral_sq]
    congr 1; ext x; congr 1; rw [h_mean]; dsimp only [ψ_c]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [weakGmmScore_apply]; ring
  have hclt := tendstoInDistribution_sqrt_mul_empWeakExpectation_sub hindep hX φ hψ_c
    (show HasLaw Z (gaussianReal 0 (measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ_c x ^ 2) -
      (measureWeakExpectation P φ ψ_c) ^ 2).toNNReal) μ' by rwa [← h_var])
  have h_emp : (fun (n : ℕ) ω ↦ √(n : ℝ) * dotProduct c (WithLp.ofLp
      (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) *
        (empWeakExpectation φ ψ_c n (fun i ↦ X i ω) - measureWeakExpectation P φ ψ_c) := by
    ext n ω; congr 1; rw [h_mean, empWeakExpectation_def]; dsimp only [dotProduct, ψ_c]
    simp only [empWeakGmmDiscrepancy_apply, empWeakMoment_def, mul_sub, Finset.sum_sub_distrib]
    congr 1; symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [h_emp]

private lemma aemeasurable_empWeakGmmDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K : ℕ} {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (n : ℕ) :
    AEMeasurable (fun ω ↦ empWeakGmmDiscrepancy φ j m n (fun i ↦ X i ω)) μ :=
  (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun k ↦ by
      simp only [empWeakMoment_def]
      exact ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
        (((continuous_pow (j k)).mul φ.continuous).measurable).comp_aemeasurable
          (hX i).aemeasurable).const_mul _).sub aemeasurable_const)

/-- Full multivariate central limit theorem for the empirical weak GMM discrepancy vector:
`√n • g_n(m(θ₀))` converges in distribution to `multivariateGaussian 0 (weakMomentCovMatrix P φ j)`.
-/
theorem tendstoInDistribution_sqrt_mul_empWeakGmmDiscrepancy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {K : ℕ} {P : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (hZ : HasLaw Z (multivariateGaussian 0 (weakMomentCovMatrix P φ j)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))
      atTop Z (fun _ ↦ μ) μ' := by
  have : IsProbabilityMeasure P := isProb_of_hasLaw (hX 0)
  have hS : (weakMomentCovMatrix P φ j).PosSemidef := posSemidef_weakMomentCovMatrix P φ j
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) •
      empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)) μ :=
    (measurable_const_smul √(n : ℝ)).comp_aemeasurable
      (aemeasurable_empWeakGmmDiscrepancy hX φ j _ n)
  rw [tendstoInDistribution_multivariateGaussian_iff hS hmeas hZ]
  intro u
  have hnn : 0 ≤ u.ofLp ⬝ᵥ (weakMomentCovMatrix P φ j).mulVec u.ofLp := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg u.ofLp
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (weakMomentCovMatrix P φ j).mulVec u.ofLp) hnn
  have hvu : (u.ofLp ⬝ᵥ (weakMomentCovMatrix P φ j).mulVec u.ofLp).toNNReal = vu :=
    NNReal.coe_injective (by rw [Real.coe_toNNReal _ hnn]; rfl)
  have h1d := tendstoInDistribution_sqrt_mul_dotProduct_empWeakGmmDiscrepancy
    (μ' := gaussianReal 0 vu) (Z := id) hindep hX φ j (WithLp.ofLp u) (hvu ▸ HasLaw.id)
  have hpt : (fun (n : ℕ) ω ↦
      ⟪√(n : ℝ) • empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω), u⟫) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * dotProduct (WithLp.ofLp u) (WithLp.ofLp
        (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))) := by
    ext n ω; rw [real_inner_smul_left, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  simpa only [inner_zero_left, hpt] using h1d

/-! ### 5. Condition 4 — Smoothness of the Moment Map and Differentiation Under the Integral -/

/-- Fréchet derivative of the weak GMM score with respect to the parameter. -/
theorem hasFDerivAt_weakGmmScore_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) {m : E → Fin K → ℝ} {θ₀ : E} {k : Fin K}
    {L : E →L[ℝ] ℝ} (hm : HasFDerivAt (fun θ ↦ m θ k) L θ₀) (x : ℝ) :
    HasFDerivAt (fun θ ↦ weakGmmScore φ j (m θ) x k) (-L) θ₀ := by
  simpa only [weakGmmScore_apply] using hm.const_sub (x ^ (j k) * φ x)

theorem fderiv_weakGmmScore_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : E → Fin K → ℝ) (θ₀ : E) (k : Fin K) (x : ℝ) :
    fderiv ℝ (fun θ ↦ weakGmmScore φ j (m θ) x k) θ₀ = -fderiv ℝ (fun θ ↦ m θ k) θ₀ := by
  by_cases hm : DifferentiableAt ℝ (fun θ ↦ m θ k) θ₀
  · exact (hasFDerivAt_weakGmmScore_param φ j hm.hasFDerivAt x).fderiv
  · have hnot : ¬DifferentiableAt ℝ (fun θ ↦ weakGmmScore φ j (m θ) x k) θ₀ := fun h ↦ hm <| by
      have hsub := h.const_sub (x ^ (j k) * φ x)
      rwa [show (fun y ↦ x ^ j k * φ x - weakGmmScore φ j (m y) x k) = fun θ ↦ m θ k from
        funext fun θ ↦ by simp [weakGmmScore_apply]] at hsub
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hm, neg_zero]

/-- Differentiation under the integral sign for the weak GMM score. -/
theorem integral_fderiv_weakGmmScore_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (m : E → Fin K → ℝ) (θ₀ : E) (k : Fin K) :
    ∫ x, fderiv ℝ (fun θ ↦ weakGmmScore φ j (m θ) x k) θ₀ ∂P = -fderiv ℝ (fun θ ↦ m θ k) θ₀ := by
  simp_rw [fderiv_weakGmmScore_param]; simp

/-- Action of the coordinate Fréchet derivative of `m` in terms of `weakMomentJacobian m θ`. -/
theorem fderiv_coord_eq_mulVec_weakMomentJacobian {K p : ℕ}
    (m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ) (θ v : EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    fderiv ℝ (fun ϑ ↦ m ϑ k) θ v = (weakMomentJacobian m θ).mulVec (WithLp.ofLp v) k := by
  have hv : v = ∑ r : Fin p, v r • EuclideanSpace.single r (1 : ℝ) := by
    ext r; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, weakMomentJacobian_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Fréchet derivative of the empirical weak GMM objective with respect to `θ` for symmetric `W`. -/
theorem hasFDerivAt_empWeakGmmObjective {K p : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (hm : DifferentiableAt ℝ m θ) (n : ℕ) (x : ℕ → ℝ) :
    HasFDerivAt (fun ϑ ↦ empWeakGmmObjective W φ j (m ϑ) n x)
      ((-2 : ℝ) • innerSL ℝ (WithLp.toLp 2 (((weakMomentJacobian m θ)ᵀ * W).mulVec
        (WithLp.ofLp (empWeakGmmDiscrepancy φ j (m θ) n x))))) θ := by
  let g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin K) :=
    fun ϑ ↦ empWeakGmmDiscrepancy φ j (m ϑ) n x
  let J : Matrix (Fin K) (Fin p) ℝ := weakMomentJacobian m θ
  let L_J := LinearMap.toContinuousLinearMap J.toEuclideanLin
  let L_W := LinearMap.toContinuousLinearMap W.toEuclideanLin
  have hg_fderiv : HasFDerivAt g (-L_J) θ := by
    have hpi : HasFDerivAt (fun ϑ k ↦ empWeakMoment φ (j k) n x - m ϑ k)
        (ContinuousLinearMap.pi fun k ↦ -fderiv ℝ (fun ϑ ↦ m ϑ k) θ) θ :=
      hasFDerivAt_pi.mpr fun k ↦ ((differentiableAt_pi.mp hm) k).hasFDerivAt.const_sub _
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.hasFDerivAt.comp θ
      hpi).congr_fderiv ?_
    ext v k; simp [L_J, J, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      fderiv_coord_eq_mulVec_weakMomentJacobian]
  have hQ_inner : (fun ϑ ↦ empWeakGmmObjective W φ j (m ϑ) n x) = fun ϑ ↦ ⟪g ϑ, L_W (g ϑ)⟫ := by
    ext ϑ; simp only [empWeakGmmObjective_def, gmmQuadForm_def, g, L_W, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hQ_inner]
  refine (hg_fderiv.inner ℝ (L_W.hasFDerivAt.comp θ hg_fderiv)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_apply, neg_apply, innerSL_apply_apply, L_J, L_W, LinearMap.coe_toContinuousLinearMap',
    smul_eq_mul, inner_neg_right, inner_neg_left, map_neg]
  have hsymm : ⟪g θ, W.toEuclideanLin (J.toEuclideanLin v)⟫ =
      ⟪W.toEuclideanLin (g θ), J.toEuclideanLin v⟫ := by
    let y : Fin K → ℝ := WithLp.ofLp (J.toEuclideanLin v)
    change ⟪g θ, WithLp.toLp 2 (W.mulVec y)⟫ =
      ⟪WithLp.toLp 2 (W.mulVec (WithLp.ofLp (g θ))), WithLp.toLp 2 y⟫
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hWab : W a b = W b a := by
      simpa only [Matrix.transpose_apply] using (congr_fun (congr_fun hW a) b).symm
    rw [hWab]; ring
  have hadj : ⟪W.toEuclideanLin (g θ), J.toEuclideanLin v⟫ =
      ⟪WithLp.toLp 2 ((Jᵀ * W).mulVec (WithLp.ofLp (g θ))), v⟫ := by
    let w : Fin K → ℝ := W.mulVec (WithLp.ofLp (g θ))
    rw [show (Jᵀ * W).mulVec (WithLp.ofLp (g θ)) = Jᵀ.mulVec w from
      (Matrix.mulVec_mulVec _ _ _).symm]
    change ⟪WithLp.toLp 2 w, WithLp.toLp 2 (J.mulVec (WithLp.ofLp v))⟫ =
      ⟪WithLp.toLp 2 (Jᵀ.mulVec w), v⟫
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [Function.comp_apply]
  rw [real_inner_comm (W.toEuclideanLin (g θ)) (J.toEuclideanLin v), hsymm, hadj]
  dsimp only [J, g]; ring

/-! ### 6. Proposition 3.1 — Consistency, Multivariate Asymptotic Normality, and Efficiency -/

/-- Strong consistency of approximate weak GMM estimators over a compact parameter set `K_Θ`. -/
theorem ae_tendsto_weakGmmEstimator {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Measure ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) {m : Θ → Fin K → ℝ} {K_Θ : Set Θ}
    (hK : IsCompact K_Θ) (hm_cont : ContinuousOn m K_Θ)
    (hid : IsFiniteWeakMomentIdentifiableOn m K_Θ)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ K_Θ) (hm₀ : m θ₀ = fun k ↦ weakMoment P φ (j k))
    {θ_hat : ℕ → Ω → Θ} {ε : ℕ → Ω → ℝ}
    (h_est : ∀ᵐ ω ∂μ, (∀ n, θ_hat n ω ∈ K_Θ) ∧ Tendsto (fun n ↦ ε n ω) atTop (𝓝 0) ∧
      ∀ n, empWeakGmmObjective W φ j (m (θ_hat n ω)) n (fun i ↦ X i ω) ≤
        empWeakGmmObjective W φ j (m θ₀) n (fun i ↦ X i ω) + ε n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀) := by
  filter_upwards [ae_tendsto_empWeakGmmDiscrepancy_true hindep hX φ j, h_est] with
    ω hδ ⟨hmem, hε, hmin⟩
  have hQ0 : Tendsto (fun n ↦ empWeakGmmObjective W φ j (m θ₀) n (fun i ↦ X i ω)) atTop (𝓝 0) := by
    simp only [empWeakGmmObjective_def, hm₀]
    simpa only [Function.comp_def, gmmQuadForm_zero] using
      ((continuous_gmmQuadForm W).tendsto 0).comp hδ
  have hQn : Tendsto (fun n ↦ empWeakGmmObjective W φ j (m (θ_hat n ω)) n (fun i ↦ X i ω))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hQ0.add hε)
      (fun n ↦ empWeakGmmObjective_nonneg hW.posSemidef φ j (m (θ_hat n ω)) n _) hmin
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun θ hθ hpt ↦ ?_
  let l : Filter ℕ := comap (fun n ↦ θ_hat n ω) (𝓝[K_Θ] θ) ⊓ atTop
  have hl_ne : l.NeBot := by
    have hmap_ne : (map (fun n ↦ θ_hat n ω) l).NeBot := by
      have hle : map (fun n ↦ θ_hat n ω) atTop ≤ 𝓟 K_Θ :=
        le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmem))
      rw [Filter.push_pull', nhdsWithin, inf_assoc, inf_of_le_right hle]; exact hpt
    exact hmap_ne.of_map
  have hθ_l : Tendsto (fun n ↦ θ_hat n ω) l (𝓝[K_Θ] θ) := tendsto_comap.mono_left inf_le_left
  have hm_l : Tendsto (fun n ↦ m (θ_hat n ω)) l (𝓝 (m θ)) := ((hm_cont θ hθ).tendsto).comp hθ_l
  have hpop_l : Tendsto (fun n ↦ popWeakGmmDiscrepancy P φ j (m (θ_hat n ω))) l
      (𝓝 (popWeakGmmDiscrepancy P φ j (m θ))) :=
    ((continuous_popWeakGmmDiscrepancy P φ j).tendsto (m θ)).comp hm_l
  have hδ_l : Tendsto (fun n ↦
      empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)) l (𝓝 0) :=
    hδ.mono_left inf_le_right
  have hemp_l : Tendsto (fun n ↦ empWeakGmmDiscrepancy φ j (m (θ_hat n ω)) n (fun i ↦ X i ω)) l
      (𝓝 (popWeakGmmDiscrepancy P φ j (m θ))) := by
    have h_eq : (fun n ↦ empWeakGmmDiscrepancy φ j (m (θ_hat n ω)) n (fun i ↦ X i ω)) =
        fun n ↦ popWeakGmmDiscrepancy P φ j (m (θ_hat n ω)) +
          empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω) :=
      funext fun n ↦ empWeakGmmDiscrepancy_eq_popWeakGmmDiscrepancy_add P φ j (m (θ_hat n ω)) n _
    rw [h_eq]; simpa only [add_zero] using hpop_l.add hδ_l
  have hQ_l : Tendsto (fun n ↦ empWeakGmmObjective W φ j (m (θ_hat n ω)) n (fun i ↦ X i ω)) l
      (𝓝 (popWeakGmmObjective P W φ j (m θ))) :=
    ((continuous_gmmQuadForm W).tendsto _).comp hemp_l
  have hQ_zero : popWeakGmmObjective P W φ j (m θ) = 0 :=
    tendsto_nhds_unique hQ_l (hQn.mono_left inf_le_right)
  exact (popWeakGmmObjective_eq_zero_iff P hW φ j hid hθ₀ hm₀ hθ).mp hQ_zero

/-- Exact-minimizer specialization of `ae_tendsto_weakGmmEstimator`. -/
theorem ae_tendsto_weakGmmEstimator_exact {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Measure ℝ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) {m : Θ → Fin K → ℝ} {K_Θ : Set Θ}
    (hK : IsCompact K_Θ) (hm_cont : ContinuousOn m K_Θ)
    (hid : IsFiniteWeakMomentIdentifiableOn m K_Θ)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ K_Θ) (hm₀ : m θ₀ = fun k ↦ weakMoment P φ (j k)) {θ_hat : ℕ → Ω → Θ}
    (h_est : ∀ᵐ ω ∂μ, (∀ n, θ_hat n ω ∈ K_Θ) ∧
      ∀ n, empWeakGmmObjective W φ j (m (θ_hat n ω)) n (fun i ↦ X i ω) ≤
        empWeakGmmObjective W φ j (m θ₀) n (fun i ↦ X i ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀) := by
  refine ae_tendsto_weakGmmEstimator hW hindep hX φ j hK hm_cont hid hθ₀ hm₀ (ε := fun _ _ ↦ 0) ?_
  filter_upwards [h_est] with ω ⟨hmem, hmin⟩
  exact ⟨hmem, tendsto_const_nhds, fun n ↦ by simpa only [add_zero] using hmin n⟩

/-- When `Wᵀ = W`, `weakGmmAsympCov G W S` factors as `B * S * Bᵀ` where
`B = (Gᵀ * W * G)⁻¹ * Gᵀ * W`. -/
theorem weakGmmAsympCov_eq_mul_transpose {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (S : Matrix (Fin K) (Fin K) ℝ) :
    weakGmmAsympCov G W S =
      ((Gᵀ * W * G)⁻¹ * Gᵀ * W) * S * ((Gᵀ * W * G)⁻¹ * Gᵀ * W)ᵀ := by
  have hGWG : (Gᵀ * W * G)ᵀ = Gᵀ * W * G := by
    simp only [transpose_mul, transpose_transpose, hW, Matrix.mul_assoc]
  have hinv : ((Gᵀ * W * G)⁻¹)ᵀ = (Gᵀ * W * G)⁻¹ := by rw [transpose_nonsing_inv, hGWG]
  rw [weakGmmAsympCov_def]
  simp only [transpose_mul, transpose_transpose, hW, ← Matrix.mul_assoc]; rw [hinv]

theorem posSemidef_weakGmmAsympCov {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef) : (weakGmmAsympCov G W S).PosSemidef := by
  rw [weakGmmAsympCov_eq_mul_transpose G hW S]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same ((Gᵀ * W * G)⁻¹ * Gᵀ * W)

/-- Influence-function covariance representation of the GMM sandwich matrix. -/
theorem integral_weakGmmInfluenceFun_mul_eq_weakGmmAsympCov {K p : ℕ}
    (P : Measure ℝ) [IsProbabilityMeasure P] (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (a b : Fin p) :
    ∫ x, weakGmmInfluenceFun G W φ j (fun k ↦ weakMoment P φ (j k)) x a *
      weakGmmInfluenceFun G W φ j (fun k ↦ weakMoment P φ (j k)) x b ∂P =
      weakGmmAsympCov G W (weakMomentCovMatrix P φ j) a b := by
  let B : Matrix (Fin p) (Fin K) ℝ := (Gᵀ * W * G)⁻¹ * Gᵀ * W
  let g : Fin K → ℝ → ℝ := fun k x ↦ weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x k
  have hg_Lp (k : Fin K) : MemLp (g k) 2 P :=
    (memLp_two_pow_mul_schwartz P φ (j k)).sub (memLp_const _)
  have hint (k l : Fin K) : Integrable (fun x ↦ B a k * B b l * (g k x * g l x)) P :=
    ((hg_Lp k).integrable_mul (hg_Lp l)).const_mul (B a k * B b l)
  have h_expand : (fun x ↦ weakGmmInfluenceFun G W φ j (fun k ↦ weakMoment P φ (j k)) x a *
      weakGmmInfluenceFun G W φ j (fun k ↦ weakMoment P φ (j k)) x b) =
      fun x ↦ ∑ k : Fin K, ∑ l : Fin K, B a k * B b l * (g k x * g l x) := by
    ext x; simp only [weakGmmInfluenceFun_apply, Matrix.mulVec, dotProduct]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change (B a k * g k x) * (B b l * g l x) = B a k * B b l * (g k x * g l x); ring
  rw [h_expand, integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun l _ ↦ hint k l)),
    weakGmmAsympCov_eq_mul_transpose G hW]
  change (∑ k : Fin K, ∫ x, ∑ l : Fin K, B a k * B b l * (g k x * g l x) ∂P) =
    (B * weakMomentCovMatrix P φ j * Bᵀ) a b
  have h_rhs : (B * weakMomentCovMatrix P φ j * Bᵀ) a b =
      ∑ k : Fin K, ∑ l : Fin K, B a k * B b l * weakMomentCovMatrix P φ j k l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h_rhs]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (fun l _ ↦ hint k l)]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, ← weakMomentCovMatrix_apply_eq_integral P φ j k l]

private lemma foc_of_isLocalMin_empWeakGmmObjective {K p : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (hm : DifferentiableAt ℝ m θ) (n : ℕ) (x : ℕ → ℝ)
    (hmin : IsLocalMin (fun ϑ ↦ empWeakGmmObjective W φ j (m ϑ) n x) θ) :
    ((weakMomentJacobian m θ)ᵀ * W).mulVec
      (WithLp.ofLp (empWeakGmmDiscrepancy φ j (m θ) n x)) = 0 := by
  have hzero := hmin.hasFDerivAt_eq_zero (hasFDerivAt_empWeakGmmObjective hW φ j hm n x)
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (((weakMomentJacobian m θ)ᵀ * W).mulVec
    (WithLp.ofLp (empWeakGmmDiscrepancy φ j (m θ) n x)))
  have hinner0 : innerSL ℝ w = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hself : ⟪w, w⟫ = 0 := by simpa using congr_arg (fun L ↦ L w) hinner0
  exact congr_arg WithLp.ofLp (inner_self_eq_zero.mp hself)

private lemma mem_ball_segment {p : ℕ} {θ₀ θ : EuclideanSpace ℝ (Fin p)} {r t : ℝ}
    (hθ : θ ∈ Metric.ball θ₀ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    θ₀ + t • (θ - θ₀) ∈ Metric.ball θ₀ r := by
  rw [Metric.mem_ball] at hθ ⊢
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
  calc t * dist θ θ₀ ≤ 1 * dist θ θ₀ := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
    _ = dist θ θ₀ := one_mul _
    _ < r := hθ

private lemma m_sub_eq_integral_jacobian {K p : ℕ}
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ₀ θ : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hθ : θ ∈ Metric.ball θ₀ r)
    (hdiff : ∀ ϑ ∈ Metric.ball θ₀ r, DifferentiableAt ℝ m ϑ)
    (hcont : ∀ k i, ContinuousOn (fun ϑ ↦ weakMomentJacobian m ϑ k i) (Metric.ball θ₀ r))
    (k : Fin K) :
    m θ k - m θ₀ k =
      (Matrix.of fun k' i ↦ ∫ t in (0 : ℝ)..1,
        weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k' i).mulVec (WithLp.ofLp (θ - θ₀)) k := by
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ θ₀ + t • (θ - θ₀)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ Metric.ball θ₀ r := fun t ht ↦
    mem_ball_segment hθ (by simpa [Set.uIcc_of_le zero_le_one] using ht)
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ m (γ s) k)
        (∑ i : Fin p, weakMomentJacobian m (γ t) k i * (θ - θ₀) i) t := fun t ht ↦ by
    have hγ' : HasDerivAt γ (θ - θ₀) t := by
      simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const (θ - θ₀)).const_add θ₀
    have hm_at : HasFDerivAt (fun ϑ ↦ m ϑ k) (fderiv ℝ (fun ϑ ↦ m ϑ k) (γ t)) (γ t) :=
      ((differentiableAt_pi.mp (hdiff (γ t) (hγ_mem t ht))) k).hasFDerivAt
    have hcomp := hm_at.comp_hasDerivAt t hγ'
    rwa [fderiv_coord_eq_mulVec_weakMomentJacobian, Matrix.mulVec, dotProduct] at hcomp
  have hint_i (i : Fin p) :
      IntervalIntegrable (fun t ↦ weakMomentJacobian m (γ t) k i * (θ - θ₀) i) volume 0 1 :=
    (((hcont k i).comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const).intervalIntegrable
  have hsum_int : IntervalIntegrable
      (fun t ↦ ∑ i : Fin p, weakMomentJacobian m (γ t) k i * (θ - θ₀) i) volume 0 1 :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((hcont k i).comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsum_int
  have hγ1 : γ 1 = θ := by simp [γ]
  have hγ0 : γ 0 = θ₀ := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
    integral_finsetSum Finset.univ fun i _ ↦ (hint_i i).1]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const]

private lemma continuousOn_avgJacobian {K p : ℕ}
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hcont : ∀ k i, ContinuousOn (fun ϑ ↦ weakMomentJacobian m ϑ k i) (Metric.closedBall θ₀ r))
    (k : Fin K) (i : Fin p) :
    ContinuousOn (fun θ ↦ ∫ t in (0 : ℝ)..1, weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k i)
      (Metric.ball θ₀ r) := by
  have hcomp_bdd : ∃ C : ℝ, ∀ ϑ ∈ Metric.closedBall θ₀ r, ‖weakMomentJacobian m ϑ k i‖ ≤ C := by
    by_cases hne : (Metric.closedBall θ₀ r).Nonempty
    · obtain ⟨ϑ_max, _, hmax⟩ := (isCompact_closedBall θ₀ r).exists_isMaxOn hne (hcont k i).norm
      exact ⟨‖weakMomentJacobian m ϑ_max k i‖, fun ϑ hϑ ↦ hmax hϑ⟩
    · exact ⟨0, fun ϑ hϑ ↦ (hne ⟨ϑ, hϑ⟩).elim⟩
  obtain ⟨C, hC⟩ := hcomp_bdd
  have heq : (fun θ ↦ ∫ t in (0 : ℝ)..1, weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k i) =
      fun θ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k i :=
    funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · intro θ hθ
    have hcont_t : ContinuousOn (fun t : ℝ ↦ weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k i)
        (Set.Icc 0 1) :=
      (hcont k i).comp (by fun_prop : Continuous (fun t : ℝ ↦ θ₀ + t • (θ - θ₀))).continuousOn
        fun t ht ↦ Metric.ball_subset_closedBall (mem_ball_segment hθ ht)
    exact (hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro θ hθ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC _ (Metric.ball_subset_closedBall (mem_ball_segment hθ (Set.Ioc_subset_Icc_self ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hcont k i).comp (by fun_prop : Continuous (fun θ ↦ θ₀ + t • (θ - θ₀))).continuousOn
      fun θ hθ ↦ Metric.ball_subset_closedBall (mem_ball_segment hθ (Set.Ioc_subset_Icc_self ht))

private lemma measurable_piecewise_ball {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {x₀ : E} {r : ℝ} [DecidablePred (· ∈ Metric.ball x₀ r)] {f : E → F} {c : F}
    (hf : ContinuousOn f (Metric.ball x₀ r)) :
    Measurable (fun x ↦ if x ∈ Metric.ball x₀ r then f x else c) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (fun x ↦ if x ∈ Metric.ball x₀ r then f x else c) ⁻¹' U =
      (Metric.ball x₀ r ∩ f ⁻¹' U) ∪ (if c ∈ U then (Metric.ball x₀ r)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ r <;> by_cases hc : c ∈ U <;>
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_empty_iff_false, hx, hc, ↓reduceIte, true_and, false_and, or_false, or_true,
        not_true_eq_false, not_false_eq_true]
  rw [hpre]
  have hopen1 : IsOpen (Metric.ball x₀ r ∩ f ⁻¹' U) :=
    hf.isOpen_inter_preimage Metric.isOpen_ball hU
  refine hopen1.measurableSet.union ?_
  split_ifs
  · exact Metric.isOpen_ball.measurableSet.compl
  · exact MeasurableSet.empty

private lemma continuous_matrix_transpose {α β : Type*} :
    Continuous (Matrix.transpose : Matrix α β ℝ → Matrix β α ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)

private lemma continuous_matrix_mul {α β γ : Type*} [Fintype β] :
    Continuous (fun p : Matrix α β ℝ × Matrix β γ ℝ ↦ p.1 * p.2) :=
  continuous_pi fun i ↦ continuous_pi fun k ↦
    continuous_finsetSum Finset.univ fun j _ ↦ by
      change Continuous (fun p : Matrix α β ℝ × Matrix β γ ℝ ↦ p.1 i j * p.2 j k)
      fun_prop

private lemma measurable_matrix_mul {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype β]
    {f : Ω → Matrix α β ℝ} {g : Ω → Matrix β γ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω * g ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
    Finset.measurable_fun_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hf).mul
        ((Matrix.measurable_apply (i := j) (j := k)).comp hg)

/-- Full multivariate asymptotic normality of an actual weak GMM minimizer `θ_hat` under `C¹`
regularity of the moment map `m`, interiority `θ₀ ∈ interior K_Θ`, global finite-moment
identifiability on compact `K_Θ`, and full column rank of the Jacobian `weakMomentJacobian m θ₀`.
-/
theorem tendstoInDistribution_sqrt_mul_weakGmmEstimator_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {K p : ℕ} {P : Measure ℝ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    {m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ} {K_Θ : Set (EuclideanSpace ℝ (Fin p))}
    {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hK : IsCompact K_Θ) (hθ₀_int : θ₀ ∈ interior K_Θ)
    (hm_cont : ContinuousOn m K_Θ) (hm_c1 : ContDiffAt ℝ 1 m θ₀)
    (hid : IsFiniteWeakMomentIdentifiableOn m K_Θ)
    (hm₀ : m θ₀ = fun k ↦ weakMoment P φ (j k))
    (hJ : IsLocallyIdentifiableJacobian (weakMomentJacobian m θ₀))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (h_min : ∀ᵐ ω ∂μ, ∀ n, θ_hat n ω ∈ K_Θ ∧
      ∀ θ ∈ K_Θ, empWeakGmmObjective W φ j (m (θ_hat n ω)) n (fun i ↦ X i ω) ≤
        empWeakGmmObjective W φ j (m θ) n (fun i ↦ X i ω))
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0
      (weakGmmAsympCov (weakMomentJacobian m θ₀) W (weakMomentCovMatrix P φ j))) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop Z
      (fun _ ↦ μ) μ' := by
  classical
  have : IsProbabilityMeasure P := ⟨by
    rw [← (hX 0).map_eq, Measure.map_apply_of_aemeasurable (hX 0).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hθ₀_mem : θ₀ ∈ K_Θ := interior_subset hθ₀_int
  have hW_symm : Wᵀ = W := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hW.isHermitian
  have hcons : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀) := by
    refine ae_tendsto_weakGmmEstimator_exact hW hindep hX φ j hK hm_cont hid hθ₀_mem hm₀ ?_
    filter_upwards [h_min] with ω hω
    exact ⟨fun n ↦ (hω n).1, fun n ↦ (hω n).2 θ₀ hθ₀_mem⟩
  obtain ⟨U, hU_nhds, hU_c1⟩ := hm_c1.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU_nhds (isOpen_interior.mem_nhds hθ₀_int))
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_sub_ball : Metric.closedBall θ₀ r ⊆ Metric.ball θ₀ r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  have hball_sub_int : Metric.ball θ₀ r ⊆ interior K_Θ :=
    (Metric.ball_subset_closedBall.trans hcb_sub_ball).trans (hr₀_sub.trans Set.inter_subset_right)
  have hU_open_c1 : ContDiffOn ℝ 1 m (Metric.ball θ₀ r₀) :=
    hU_c1.mono (hr₀_sub.trans Set.inter_subset_left)
  have hdiff_cb : ∀ ϑ ∈ Metric.closedBall θ₀ r, DifferentiableAt ℝ m ϑ := fun ϑ hϑ ↦
    (hU_open_c1.differentiableOn (by simp) ϑ (hcb_sub_ball hϑ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hcb_sub_ball hϑ))
  have hfderiv_cont : ContinuousOn (fderiv ℝ m) (Metric.closedBall θ₀ r) :=
    (hU_open_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hcb_sub_ball
  have hJ_cont_entry (k : Fin K) (i : Fin p) :
      ContinuousOn (fun ϑ ↦ weakMomentJacobian m ϑ k i) (Metric.closedBall θ₀ r) := by
    have hcont_f : ContinuousOn (fun ϑ ↦ fderiv ℝ m ϑ (EuclideanSpace.single i (1 : ℝ)) k)
        (Metric.closedBall θ₀ r) :=
      ((continuous_apply k).comp (ContinuousLinearMap.apply ℝ (Fin K → ℝ)
        (EuclideanSpace.single i (1 : ℝ))).continuous).comp_continuousOn hfderiv_cont
    refine hcont_f.congr fun ϑ hϑ ↦ ?_
    have hcoord : HasFDerivAt (fun x ↦ m x k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp (fderiv ℝ m ϑ)) ϑ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).hasFDerivAt.comp ϑ
        (hdiff_cb ϑ hϑ).hasFDerivAt
    rw [weakMomentJacobian_apply, hcoord.fderiv]; rfl
  let J₀ : Matrix (Fin K) (Fin p) ℝ := weakMomentJacobian m θ₀
  let J_hat_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin K) (Fin p) ℝ :=
    fun θ ↦ if θ ∈ Metric.ball θ₀ r then weakMomentJacobian m θ else J₀
  let J_avg_raw : EuclideanSpace ℝ (Fin p) → Matrix (Fin K) (Fin p) ℝ :=
    fun θ ↦ Matrix.of fun k i ↦ ∫ t in (0 : ℝ)..1,
      weakMomentJacobian m (θ₀ + t • (θ - θ₀)) k i
  let J_avg_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin K) (Fin p) ℝ :=
    fun θ ↦ if θ ∈ Metric.ball θ₀ r then J_avg_raw θ else J₀
  have hJ_hat_contOn : ContinuousOn (fun θ ↦ weakMomentJacobian m θ) (Metric.ball θ₀ r) :=
    continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun i ↦
      (hJ_cont_entry k i).mono Metric.ball_subset_closedBall
  have hJ_avg_contOn : ContinuousOn J_avg_raw (Metric.ball θ₀ r) :=
    continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun i ↦
      continuousOn_avgJacobian hJ_cont_entry k i
  have hJ_hat_meas : Measurable J_hat_fn := measurable_piecewise_ball hJ_hat_contOn
  have hJ_avg_meas : Measurable J_avg_fn := measurable_piecewise_ball hJ_avg_contOn
  have hJ_avg_at0 : J_avg_raw θ₀ = J₀ := by ext k i; simp [J_avg_raw, J₀]
  have hball_nhds : Metric.ball θ₀ r ∈ 𝓝 θ₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)
  have hJ_hat_contAt : ContinuousAt J_hat_fn θ₀ :=
    (hJ_hat_contOn.continuousAt hball_nhds).congr
      (Filter.eventually_of_mem hball_nhds fun θ hθ ↦
        (ite_eq_left_iff.mpr fun hn ↦ (hn hθ).elim).symm)
  have hJ_avg_contAt : ContinuousAt J_avg_fn θ₀ :=
    (hJ_avg_contOn.continuousAt hball_nhds).congr
      (Filter.eventually_of_mem hball_nhds fun θ hθ ↦
        (ite_eq_left_iff.mpr fun hn ↦ (hn hθ).elim).symm)
  let A_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ :=
    fun θ ↦ (J_hat_fn θ)ᵀ * W * J_avg_fn θ
  let B_fn : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin K) ℝ :=
    fun θ ↦ (A_fn θ)⁻¹ * (J_hat_fn θ)ᵀ * W
  let A₀ : Matrix (Fin p) (Fin p) ℝ := J₀ᵀ * W * J₀
  let B₀ : Matrix (Fin p) (Fin K) ℝ := A₀⁻¹ * J₀ᵀ * W
  have hA₀_pd : A₀.PosDef := posDef_transpose_mul_self_of_isLocallyIdentifiableJacobian hW hJ
  have hJtW_meas : Measurable (fun θ ↦ (J_hat_fn θ)ᵀ * W) :=
    measurable_matrix_mul (continuous_matrix_transpose.measurable.comp hJ_hat_meas) measurable_const
  have hA_meas : Measurable A_fn := measurable_matrix_mul hJtW_meas hJ_avg_meas
  have hB_meas : Measurable B_fn :=
    measurable_matrix_mul
      (measurable_matrix_mul (TauCeti.measurable_matrix_inv.comp hA_meas)
        (continuous_matrix_transpose.measurable.comp hJ_hat_meas)) measurable_const
  have hA_at0 : A_fn θ₀ = A₀ := by
    simp [A_fn, A₀, J_hat_fn, J_avg_fn, hr_pos, hJ_avg_at0, J₀]
  have hA_contAt : ContinuousAt A_fn θ₀ :=
    continuous_matrix_mul.continuousAt.comp
      ((continuous_matrix_mul.continuousAt.comp
        ((continuous_matrix_transpose.continuousAt.comp hJ_hat_contAt).prodMk
          continuousAt_const)).prodMk hJ_avg_contAt)
  have hA_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ A_fn (θ_hat n ω)) atTop (𝓝 A₀) :=
    hcons.mono fun ω hω ↦ by simpa only [Function.comp_def, hA_at0] using hA_contAt.tendsto.comp hω
  have hB_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ B_fn (θ_hat n ω)) atTop (𝓝 B₀) := by
    filter_upwards [hcons, hA_lim] with ω hω hAω
    have hJt : Tendsto (fun n ↦ (J_hat_fn (θ_hat n ω))ᵀ) atTop (𝓝 J₀ᵀ) := by
      have h0 : J_hat_fn θ₀ = J₀ := by simp [J_hat_fn, J₀]
      simpa only [Function.comp_def, h0] using
        (continuous_matrix_transpose.continuousAt.comp hJ_hat_contAt).tendsto.comp hω
    have h1 : Tendsto (fun n ↦ (A_fn (θ_hat n ω))⁻¹ * (J_hat_fn (θ_hat n ω))ᵀ) atTop
        (𝓝 (A₀⁻¹ * J₀ᵀ)) :=
      continuous_matrix_mul.continuousAt.tendsto.comp ((hA₀_pd.tendsto_inv hAω).prodMk_nhds hJt)
    exact continuous_matrix_mul.continuousAt.tendsto.comp (h1.prodMk_nhds tendsto_const_nhds)
  let g0 : ℕ → Ω → EuclideanSpace ℝ (Fin K) :=
    fun n ω ↦ √(n : ℝ) •
      empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)
  have hg_clt : TendstoInDistribution g0 atTop (id : EuclideanSpace ℝ (Fin K) → _)
      (fun _ ↦ μ) (multivariateGaussian 0 (weakMomentCovMatrix P φ j)) :=
    tendstoInDistribution_sqrt_mul_empWeakGmmDiscrepancy hindep hX φ j HasLaw.id
  have hcov_eq : B₀ * weakMomentCovMatrix P φ j * B₀ᵀ =
      weakGmmAsympCov J₀ W (weakMomentCovMatrix P φ j) :=
    (weakGmmAsympCov_eq_mul_transpose J₀ hW_symm (weakMomentCovMatrix P φ j)).symm
  have hBg_clt : TendstoInDistribution
      (fun n ω ↦ (B_fn (θ_hat n ω)).toEuclideanLin (g0 n ω)) atTop Z (fun _ ↦ μ) μ' :=
    tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
      (posSemidef_weakMomentCovMatrix P φ j) hg_clt HasLaw.id
      (fun n ↦ hB_meas.comp_aemeasurable (hθ_meas n)) hB_lim (hcov_eq.symm ▸ hZ)
  have hev_eq : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      √(n : ℝ) • (θ_hat n ω - θ₀) = (B_fn (θ_hat n ω)).toEuclideanLin (g0 n ω) := by
    filter_upwards [hcons, hA_lim, h_min] with ω hω hAω hminω
    filter_upwards [hω.eventually hball_nhds, hA₀_pd.eventually_isUnit hAω] with n hn_ball hn_unit
    have hloc_min : IsLocalMin
        (fun ϑ ↦ empWeakGmmObjective W φ j (m ϑ) n (fun i ↦ X i ω)) (θ_hat n ω) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn_ball) fun ϑ hϑ ↦
        (hminω n).2 ϑ (interior_subset (hball_sub_int hϑ))
    have hfoc := foc_of_isLocalMin_empWeakGmmObjective hW_symm φ j
      (hdiff_cb (θ_hat n ω) (Metric.ball_subset_closedBall hn_ball)) n (fun i ↦ X i ω) hloc_min
    have hg_split : WithLp.ofLp (empWeakGmmDiscrepancy φ j (m (θ_hat n ω)) n (fun i ↦ X i ω)) =
        WithLp.ofLp (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)) -
          (J_avg_raw (θ_hat n ω)).mulVec (WithLp.ofLp (θ_hat n ω - θ₀)) := by
      ext k
      have hmvt := m_sub_eq_integral_jacobian hn_ball
        (fun ϑ hϑ ↦ hdiff_cb ϑ (Metric.ball_subset_closedBall hϑ))
        (fun k' i' ↦ (hJ_cont_entry k' i').mono Metric.ball_subset_closedBall) k
      simp only [Pi.sub_apply, empWeakGmmDiscrepancy_apply]
      linarith [hmvt, congr_fun hm₀ k]
    rw [hg_split, Matrix.mulVec_sub, sub_eq_zero] at hfoc
    have hA_eq : A_fn (θ_hat n ω) *ᵥ WithLp.ofLp (θ_hat n ω - θ₀) =
        ((J_hat_fn (θ_hat n ω))ᵀ * W) *ᵥ
          WithLp.ofLp (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n
            (fun i ↦ X i ω)) := by
      have hJh : J_hat_fn (θ_hat n ω) = weakMomentJacobian m (θ_hat n ω) :=
        ite_eq_left_iff.mpr fun hn ↦ (hn hn_ball).elim
      have hJa : J_avg_fn (θ_hat n ω) = J_avg_raw (θ_hat n ω) :=
        ite_eq_left_iff.mpr fun hn ↦ (hn hn_ball).elim
      dsimp only [A_fn]
      rw [hJh, hJa, ← Matrix.mulVec_mulVec, ← hfoc]
    have hinv_A : (A_fn (θ_hat n ω))⁻¹ * A_fn (θ_hat n ω) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hn_unit)
    have hsol : WithLp.ofLp (θ_hat n ω - θ₀) =
        (B_fn (θ_hat n ω)).mulVec
          (WithLp.ofLp (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n
            (fun i ↦ X i ω))) := by
      calc WithLp.ofLp (θ_hat n ω - θ₀)
          = ((A_fn (θ_hat n ω))⁻¹ * A_fn (θ_hat n ω)).mulVec (WithLp.ofLp (θ_hat n ω - θ₀)) := by
            rw [hinv_A, Matrix.one_mulVec]
        _ = (A_fn (θ_hat n ω))⁻¹.mulVec (A_fn (θ_hat n ω) *ᵥ WithLp.ofLp (θ_hat n ω - θ₀)) := by
            rw [Matrix.mulVec_mulVec]
        _ = (B_fn (θ_hat n ω)).mulVec
              (WithLp.ofLp (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n
                (fun i ↦ X i ω))) := by
            rw [hA_eq]; dsimp only [B_fn]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ext i
    simp only [PiLp.smul_apply, Pi.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, g0,
      WithLp.ofLp_smul, Matrix.mulVec_smul, smul_eq_mul, congr_fun hsol i]
  exact hBg_clt.congr_ae_eventually_eq
    (fun n ↦ (measurable_const_smul √(n : ℝ)).comp_aemeasurable ((hθ_meas n).sub_const θ₀)) hev_eq

/-- Asymptotic normality of directional projections of the linearized weak GMM estimator. -/
theorem tendstoInDistribution_sqrt_mul_weakGmmLinearized
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {K p : ℕ} {P : Measure ℝ} (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (u : Fin p → ℝ)
    (hZ : HasLaw Z (gaussianReal 0
      (dotProduct u ((weakGmmAsympCov G W (weakMomentCovMatrix P φ j)).mulVec u)).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        dotProduct u (((Gᵀ * W * G)⁻¹ * Gᵀ * W).mulVec
          (WithLp.ofLp
            (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω)))))
      atTop Z (fun _ ↦ μ) μ' := by
  let B : Matrix (Fin p) (Fin K) ℝ := (Gᵀ * W * G)⁻¹ * Gᵀ * W
  let c : Fin K → ℝ := Bᵀ.mulVec u
  have h_quad : dotProduct u ((weakGmmAsympCov G W (weakMomentCovMatrix P φ j)).mulVec u) =
      dotProduct c ((weakMomentCovMatrix P φ j).mulVec c) := by
    rw [weakGmmAsympCov_eq_mul_transpose G hW]
    change dotProduct u ((B * weakMomentCovMatrix P φ j * Bᵀ).mulVec u) =
      dotProduct (Bᵀ.mulVec u) ((weakMomentCovMatrix P φ j).mulVec (Bᵀ.mulVec u))
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hZ' : HasLaw Z (gaussianReal 0
      (dotProduct c ((weakMomentCovMatrix P φ j).mulVec c)).toNNReal) μ' := by rwa [← h_quad]
  have hclt := tendstoInDistribution_sqrt_mul_dotProduct_empWeakGmmDiscrepancy hindep hX φ j c hZ'
  have h_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) *
      dotProduct u (B.mulVec
        (WithLp.ofLp
          (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))))) =
      fun (n : ℕ) ω ↦ √(n : ℝ) *
        dotProduct c (WithLp.ofLp
          (empWeakGmmDiscrepancy φ j (fun k ↦ weakMoment P φ (j k)) n (fun i ↦ X i ω))) := by
    ext n ω; congr 1; rw [dotProduct_mulVec, ← mulVec_transpose]
  rwa [h_eq]

/-- Reduction to the efficient asymptotic covariance matrix under optimal weighting `W = S⁻¹`. -/
theorem weakGmmAsympCov_inv_eq_weakGmmEfficientCov {K p : ℕ}
    (G : Matrix (Fin K) (Fin p) ℝ) {S : Matrix (Fin K) (Fin K) ℝ} (hS : IsUnit S.det) :
    weakGmmAsympCov G S⁻¹ S = weakGmmEfficientCov G S := by
  rw [weakGmmAsympCov_def, weakGmmEfficientCov_def]
  have h1 : (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹ * S = (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ := by
    rw [Matrix.mul_assoc ((Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ) S⁻¹ S, nonsing_inv_mul _ hS, Matrix.mul_one]
  rw [h1]
  by_cases hG : IsUnit (Gᵀ * S⁻¹ * G).det
  · calc (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹ * G * (Gᵀ * S⁻¹ * G)⁻¹
        = ((Gᵀ * S⁻¹ * G)⁻¹ * (Gᵀ * S⁻¹ * G)) * (Gᵀ * S⁻¹ * G)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Gᵀ * S⁻¹ * G)⁻¹ := by rw [nonsing_inv_mul _ hG, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ hG]; simp

/-- Gauss–Markov / Hansen optimal-weighting matrix decomposition. -/
theorem weakGmmAsympCov_sub_weakGmmEfficientCov_eq {K p : ℕ}
    (G : Matrix (Fin K) (Fin p) ℝ) {W S : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (hS_symm : Sᵀ = S) (hS_det : IsUnit S.det)
    (hGWG : IsUnit (Gᵀ * W * G).det) (hGSG : IsUnit (Gᵀ * S⁻¹ * G).det) :
    weakGmmAsympCov G W S - weakGmmEfficientCov G S =
      ((Gᵀ * W * G)⁻¹ * Gᵀ * W - (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹) * S *
        ((Gᵀ * W * G)⁻¹ * Gᵀ * W - (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹)ᵀ := by
  let B : Matrix (Fin p) (Fin K) ℝ := (Gᵀ * W * G)⁻¹ * Gᵀ * W
  let B₀ : Matrix (Fin p) (Fin K) ℝ := (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS_symm]
  have hGSG_symm : (Gᵀ * S⁻¹ * G)ᵀ = Gᵀ * S⁻¹ * G := by
    simp only [transpose_mul, transpose_transpose, hSinv_symm, Matrix.mul_assoc]
  have hGSG_inv_symm : ((Gᵀ * S⁻¹ * G)⁻¹)ᵀ = (Gᵀ * S⁻¹ * G)⁻¹ := by
    rw [transpose_nonsing_inv, hGSG_symm]
  have hB₀_trans : B₀ᵀ = S⁻¹ * G * (Gᵀ * S⁻¹ * G)⁻¹ := by
    dsimp only [B₀]
    simp only [transpose_mul, transpose_transpose, hSinv_symm, ← Matrix.mul_assoc]
    rw [hGSG_inv_symm]
  have hSB₀ : S * B₀ᵀ = G * (Gᵀ * S⁻¹ * G)⁻¹ := by
    rw [hB₀_trans, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hS_det, Matrix.one_mul]
  have hBG : B * G = 1 := by
    dsimp only [B]
    rw [Matrix.mul_assoc ((Gᵀ * W * G)⁻¹ * Gᵀ) W G, Matrix.mul_assoc (Gᵀ * W * G)⁻¹ Gᵀ (W * G),
      ← Matrix.mul_assoc Gᵀ W G, nonsing_inv_mul _ hGWG]
  have hB₀G : B₀ * G = 1 := by
    dsimp only [B₀]
    rw [Matrix.mul_assoc ((Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ) S⁻¹ G,
      Matrix.mul_assoc (Gᵀ * S⁻¹ * G)⁻¹ Gᵀ (S⁻¹ * G),
      ← Matrix.mul_assoc Gᵀ S⁻¹ G, nonsing_inv_mul _ hGSG]
  have h1 : B * S * B₀ᵀ = weakGmmEfficientCov G S := by
    rw [Matrix.mul_assoc B S B₀ᵀ, hSB₀, ← Matrix.mul_assoc B G, hBG, Matrix.one_mul,
      weakGmmEfficientCov_def]
  have h2 : B₀ * S * B₀ᵀ = weakGmmEfficientCov G S := by
    rw [Matrix.mul_assoc B₀ S B₀ᵀ, hSB₀, ← Matrix.mul_assoc B₀ G, hB₀G, Matrix.one_mul,
      weakGmmEfficientCov_def]
  have h3 : B₀ * S * Bᵀ = weakGmmEfficientCov G S := by
    have h1_trans := congr_arg Matrix.transpose h1
    simp only [transpose_mul, transpose_transpose, hS_symm, Matrix.mul_assoc] at h1_trans
    rw [← Matrix.mul_assoc B₀ S Bᵀ] at h1_trans
    rw [h1_trans, weakGmmEfficientCov_def, hGSG_inv_symm]
  change weakGmmAsympCov G W S - weakGmmEfficientCov G S = (B - B₀) * S * (B - B₀)ᵀ
  rw [weakGmmAsympCov_eq_mul_transpose G hW S]
  change B * S * Bᵀ - weakGmmEfficientCov G S = (B - B₀) * S * (B - B₀)ᵀ
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h1, h2, h3]
  abel

/-- Loewner / positive-semidefinite optimality of the inverse-covariance weighting `W = S⁻¹`. -/
theorem posSemidef_weakGmmAsympCov_sub_weakGmmEfficientCov {K p : ℕ}
    (G : Matrix (Fin K) (Fin p) ℝ) {W S : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (hS : S.PosDef)
    (hGWG : IsUnit (Gᵀ * W * G).det) (hGSG : IsUnit (Gᵀ * S⁻¹ * G).det) :
    (weakGmmAsympCov G W S - weakGmmEfficientCov G S).PosSemidef := by
  have hS_symm : Sᵀ = S := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  rw [weakGmmAsympCov_sub_weakGmmEfficientCov_eq G hW hS_symm hS_det hGWG hGSG]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.posSemidef.mul_mul_conjTranspose_same
      ((Gᵀ * W * G)⁻¹ * Gᵀ * W - (Gᵀ * S⁻¹ * G)⁻¹ * Gᵀ * S⁻¹)

/-! ### 7. Concrete Non-Vacuity Witness -/

private lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) :=
    gaussianPDFReal_def 0 1
  rw [h]; fun_prop

private lemma integral_pos_of_continuous_nonneg_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) {x₀ : ℝ} (hg_pos : 0 < g x₀) :
    0 < ∫ x, g x := by
  rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
  exact lt_of_lt_of_le ((isOpen_lt continuous_const hg_cont).measure_pos volume ⟨x₀, hg_pos⟩)
    (measure_mono fun _ hx ↦ ne_of_gt hx)

/-- Concrete non-vacuity witness on the standard Gaussian law `gaussianReal 0 1` probed by the
standard Gaussian Schwartz kernel `gaussianKernel 1 zero_lt_one`, simultaneously witnessing positive
definiteness of the two-moment covariance matrix and Loewner optimality of `W = S⁻¹`. -/
theorem exists_gmm_asymptotics_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    let j : Fin 2 → ℕ := ![0, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := weakMomentCovMatrix P φ j
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    S.PosDef ∧
      (weakGmmAsympCov G W S - weakGmmEfficientCov G S).PosSemidef := by
  dsimp only
  let P : Measure ℝ := gaussianReal 0 1
  let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
  let j : Fin 2 → ℕ := ![0, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := weakMomentCovMatrix P φ j
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  have hφ_pos : IsPositiveSchwartzKernel φ := isPositiveSchwartzKernel_gaussianKernel 1 zero_lt_one
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (weakMomentCovMatrix_transpose P φ j) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_mulVec_weakMomentCovMatrix_eq_integral_sq]
    let q : ℝ → ℝ := fun x ↦
      ∑ k : Fin 2, c k * weakGmmScore φ j (fun k ↦ weakMoment P φ (j k)) x k
    have hq_cont : Continuous q :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (by simp only [weakGmmScore_apply]; fun_prop)
    have hq_sq_int : Integrable (fun x ↦ q x ^ 2 * gaussianPDFReal 0 1 x) volume := by
      let B : ℝ := ∑ k : Fin 2, |c k| *
        (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (j k) φ) + |weakMoment P φ (j k)|)
      have hB : ∀ x : ℝ, |q x| ≤ B := fun x ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_weakGmmScore_apply_le φ j _ x k) (abs_nonneg _))
      exact (integrable_gaussianPDFReal 0 1).bdd_mul (hq_cont.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
    have hq_ne_zero : ∃ x₀ : ℝ, q x₀ ≠ 0 := by
      by_contra h; push Not at h
      have hlim : Tendsto (fun x : ℝ ↦ c 0 * φ x + c 1 * (x * φ x)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ φ x) atTop (𝓝 0) :=
          φ.tendsto_cocompact.mono_left atTop_le_cocompact
        have h1 : Tendsto (fun x : ℝ ↦ x * φ x) atTop (𝓝 0) := by
          have heq : (fun x : ℝ ↦ x * φ x) = fun x ↦ schwartzMonomial 1 φ x := by ext x; simp
          rw [heq]; exact (schwartzMonomial 1 φ).tendsto_cocompact.mono_left atTop_le_cocompact
        simpa only [mul_zero, add_zero] using (h0.const_mul (c 0)).add (h1.const_mul (c 1))
      have hconst : ∀ x : ℝ, c 0 * φ x + c 1 * (x * φ x) =
          c 0 * weakMoment P φ 0 + c 1 * weakMoment P φ 1 := fun x ↦ by
        have hx := h x
        simp only [q, Fin.sum_univ_two, j, Matrix.cons_val_zero, Matrix.cons_val_one,
          weakGmmScore_apply, pow_zero, one_mul, pow_one] at hx
        linarith
      have hcm0 : c 0 * weakMoment P φ 0 + c 1 * weakMoment P φ 1 = 0 :=
        tendsto_nhds_unique (by simpa only [hconst] using tendsto_const_nhds) hlim
      have hlin : ∀ x : ℝ, c 0 + c 1 * x = 0 := fun x ↦ by
        have hx := hconst x; rw [hcm0] at hx
        exact (mul_eq_zero.mp (by linarith : (c 0 + c 1 * x) * φ x = 0)).resolve_right
          (hφ_pos.ne_zero x)
      have hc0 : c 0 = 0 := by simpa using hlin 0
      have hc1 : c 1 = 0 := by have h1 := hlin 1; rw [hc0, zero_add, mul_one] at h1; exact h1
      apply hc; ext k; fin_cases k
      · exact hc0
      · exact hc1
    obtain ⟨x₀, hx₀⟩ := hq_ne_zero
    have hint_eq : ∫ x, q x ^ 2 ∂P = ∫ x, q x ^ 2 * gaussianPDFReal 0 1 x := by
      have hP : P = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      rw [hP, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [gaussianPDF_def]
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul, mul_comm]
    rw [hint_eq]
    exact integral_pos_of_continuous_nonneg_pos
      ((hq_cont.pow 2).mul continuous_gaussianPDFReal_std) hq_sq_int
      (fun x ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 x))
      (mul_pos (sq_pos_of_ne_zero hx₀) (gaussianPDFReal_pos 0 1 x₀ one_ne_zero))
  have hG_inj : IsLocallyIdentifiableJacobian G := by
    intro u v huv; ext i; fin_cases i
    simpa [G, Matrix.mulVec, dotProduct] using congr_fun huv 0
  have hGWG : IsUnit (Gᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * G).det :=
    isUnit_det_transpose_mul_self_of_isLocallyIdentifiableJacobian Matrix.PosDef.one hG_inj
  have hGSG : IsUnit (Gᵀ * S⁻¹ * G).det :=
    isUnit_det_transpose_mul_self_of_isLocallyIdentifiableJacobian hS_pd.inv hG_inj
  exact ⟨hS_pd,
    posSemidef_weakGmmAsympCov_sub_weakGmmEfficientCov G Matrix.transpose_one hS_pd hGWG hGSG⟩

end Papers.arxiv_2604_23619

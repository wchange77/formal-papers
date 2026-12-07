module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DenseDiffeomorphism
public import PaperLib.Statistics.TimeSeries.SetMembership
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2608_29908.ProblemFormulation
public import Papers.arxiv_2608_29908.SystemExamples

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Counterexamples for the Real-Analytic Feature Assumption

This module formalizes the unidentifiability counterexamples for the real-analytic feature
assumption from Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample
Identification of Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».lpnMinNormLSE_col_eq_zero_of_feature_eq_zero`,
  `Papers.«arxiv-2608.29908».isLPNLeastSquaresEstimator_update_col_of_feature_eq_zero`,
  `Papers.«arxiv-2608.29908».mem_smeUncertaintySet_update_col_of_feature_eq_zero`,
  `Papers.«arxiv-2608.29908».smeDiameter_eq_top_of_update_col_mem`,
  `Papers.«arxiv-2608.29908».satisfiesNoiseAssumptions_smul`: general unidentifiability results for
  unexcited feature coordinates under least-squares and set-membership estimation, and scaling of
  noise assumptions.
* `Papers.«arxiv-2608.29908».smoothNonAnalyticStep`,
  `Papers.«arxiv-2608.29908».contDiff_smoothNonAnalyticStep`,
  `Papers.«arxiv-2608.29908».not_analyticAt_smoothNonAnalyticStep_zero`,
  `Papers.«arxiv-2608.29908».nonAnalyticCounterexampleSys`,
  `Papers.«arxiv-2608.29908».satisfiesOpenLoopLISS_nonAnalyticCounterexampleSys`,
  `Papers.«arxiv-2608.29908».satisfiesNoiseAssumptions_nonAnalyticNoise`,
  `Papers.«arxiv-2608.29908».nonAnalyticCounterexample_lse_unidentifiable`,
  `Papers.«arxiv-2608.29908».nonAnalyticCounterexample_sme_unidentifiable`: one-dimensional smooth
  non-analytic bounded-noise counterexample satisfying noise and LISS assumptions while keeping
  $a_*$ completely unidentifiable under both LSE and SME.
* `Papers.«arxiv-2608.29908».gaussianCounterexampleSys`,
  `Papers.«arxiv-2608.29908».contDiff_gaussianCounterexampleFeatures`,
  `Papers.«arxiv-2608.29908».not_hasRealAnalyticFeatures_gaussianCounterexampleFeatures`,
  `Papers.«arxiv-2608.29908».gaussianCounterexample_informative_imp_norm_add_gt`,
  `Papers.«arxiv-2608.29908».exists_universal_const_gaussianCounterexample_prob_le`:
  multi-dimensional Gaussian counterexample where reaching the informative region $\|x_t\|_2 > n_x$
  requires $\|u_t + w_t\|_2 > n_x - \sqrt{n_x}$, occurring with probability at most $e^{-c n_x}$
  for a universal constant $c > 0$ across all $n_x \ge 2$ (and probability $1$ at $n_x = 1$).

## Source correspondence

* Section 6.1 (`CounterExample.tex:7-64`): equations `\eqref{equ: non real analytic function}`
  and `\eqref{equ: counter example 1}`, Remark 1, and Figure 1 (`non_analytic_{lse,sme}.pdf`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2608_29908

/-! ### 1. General Zero-Feature Unidentifiability and Noise Scaling -/

section UnidentifiabilityAndScaling

private lemma pinv_row_eq_zero_of_col_eq_zero {T nφ : ℕ} {A : Matrix (Fin T) (Fin nφ) ℝ}
    {j₀ : Fin nφ} (hcol : ∀ t : Fin T, A t j₀ = 0) (k : Fin T) :
    A.pinv j₀ k = 0 := by
  have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      A.isHermitian_pinv_mul
  have hpinv : A.pinv = Aᵀ * (A.pinvᵀ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := A.pinv_mul_self_mul_pinv.symm
      _ = (A.pinv * A)ᵀ * A.pinv := by rw [hherm]
      _ = Aᵀ * A.pinvᵀ * A.pinv := by rw [Matrix.transpose_mul]
      _ = Aᵀ * (A.pinvᵀ * A.pinv) := Matrix.mul_assoc _ _ _
  rw [hpinv, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun t _ ↦ by simp [hcol t]

/-- When feature coordinate `j₀` vanishes along `z t` for all `t < T`, the minimum-norm
Moore–Penrose least-squares estimator `lpnMinNormLSE` assigns `0` to every entry in column `j₀`. -/
theorem lpnMinNormLSE_col_eq_zero_of_feature_eq_zero {nx nu nφ : ℕ}
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) {j₀ : Fin nφ}
    (hzero : ∀ t < T, (φ (z t)).ofLp j₀ = 0) (i : Fin nx) :
    lpnMinNormLSE φ z x T i j₀ = 0 := by
  rw [lpnMinNormLSE_def, Matrix.transpose_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hrow : (lpnDesignMatrix φ z T).pinv j₀ k = 0 :=
    pinv_row_eq_zero_of_col_eq_zero (fun t ↦ by simp [hzero t.1 t.2]) k
  simp [hrow]

private lemma toEuclideanLin_eq_of_col_eq_zero {nx nφ : ℕ} {j₀ : Fin nφ}
    {v : EuclideanSpace ℝ (Fin nφ)} (hv : v.ofLp j₀ = 0)
    {Θ Θ' : Matrix (Fin nx) (Fin nφ) ℝ} (hcol : ∀ i j, j ≠ j₀ → Θ' i j = Θ i j) :
    Θ'.toEuclideanLin v = Θ.toEuclideanLin v := by
  ext i
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj; simp [hv]
  · rw [hcol i j hj]; rfl

/-- Modifying column `j₀` of a parameter matrix preserves `IsLPNLeastSquaresEstimator` whenever
feature coordinate `j₀` vanishes for all `t < T`. -/
theorem isLPNLeastSquaresEstimator_update_col_of_feature_eq_zero {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)}
    {x : ℕ → EuclideanSpace ℝ (Fin nx)} {T : ℕ} {j₀ : Fin nφ}
    (hzero : ∀ t < T, (φ (z t)).ofLp j₀ = 0)
    {Θ Θ' : Matrix (Fin nx) (Fin nφ) ℝ} (hcol : ∀ i j, j ≠ j₀ → Θ' i j = Θ i j) :
    IsLPNLeastSquaresEstimator φ z x T Θ' ↔ IsLPNLeastSquaresEstimator φ z x T Θ := by
  simp only [isLPNLeastSquaresEstimator_iff_sum_norm_sq_le]
  have hsum : ∑ t ∈ Finset.range T, ‖x (t + 1) - Θ'.toEuclideanLin (φ (z t))‖ ^ 2 =
      ∑ t ∈ Finset.range T, ‖x (t + 1) - Θ.toEuclideanLin (φ (z t))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [toEuclideanLin_eq_of_col_eq_zero (hzero t (Finset.mem_range.mp ht)) hcol]
  rw [hsum]

/-- Modifying column `j₀` of a parameter matrix preserves membership in `smeUncertaintySet`
whenever feature coordinate `j₀` vanishes for all `t < T`. -/
theorem mem_smeUncertaintySet_update_col_of_feature_eq_zero {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)}
    {x : ℕ → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} {T : ℕ} {j₀ : Fin nφ}
    (hzero : ∀ t < T, (φ (z t)).ofLp j₀ = 0)
    {Θ Θ' : Matrix (Fin nx) (Fin nφ) ℝ} (hcol : ∀ i j, j ≠ j₀ → Θ' i j = Θ i j) :
    Θ' ∈ ProbabilityTheory.smeUncertaintySet (fun t ↦ φ (z t)) (fun t ↦ x (t + 1)) w_max T ↔
      Θ ∈ ProbabilityTheory.smeUncertaintySet (fun t ↦ φ (z t)) (fun t ↦ x (t + 1)) w_max T := by
  simp only [ProbabilityTheory.mem_smeUncertaintySet_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [toEuclideanLin_eq_of_col_eq_zero (hzero t ht) hcol]

/-- If a parameter set `U` contains a member `Θ` together with all matrices obtained by varying
entry `(i₀, j₀)` arbitrarily over `ℝ`, then `smeDiameter U = ⊤`. -/
theorem smeDiameter_eq_top_of_update_col_mem {nx nφ : ℕ}
    {U : Set (Matrix (Fin nx) (Fin nφ) ℝ)} {Θ : Matrix (Fin nx) (Fin nφ) ℝ}
    (i₀ : Fin nx) (j₀ : Fin nφ)
    (hmem : ∀ a : ℝ, (Matrix.of fun i j ↦
      if j = j₀ then (if i = i₀ then a else Θ i j₀) else Θ i j) ∈ U) :
    ProbabilityTheory.smeDiameter U = ⊤ := by
  have hgt : ∀ R : ℝ, 0 ≤ R → ENNReal.ofReal R < ProbabilityTheory.smeDiameter U := by
    intro R hR
    rw [ProbabilityTheory.ofReal_lt_smeDiameter_iff hR]
    let Θ₁ := Matrix.of fun i j ↦ if j = j₀ then (if i = i₀ then (0 : ℝ) else Θ i j₀) else Θ i j
    let Θ₂ := Matrix.of fun i j ↦ if j = j₀ then (if i = i₀ then R + 1 else Θ i j₀) else Θ i j
    refine ⟨Θ₁, hmem 0, Θ₂, hmem (R + 1), ?_⟩
    have hfro : |Θ₁ i₀ j₀ - Θ₂ i₀ j₀| ≤ ‖Θ₁ - Θ₂‖ := by
      have hsq : (Θ₁ i₀ j₀ - Θ₂ i₀ j₀) ^ 2 ≤ ‖Θ₁ - Θ₂‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        have hrow : ∑ j : Fin nφ, (Θ₁ - Θ₂) i₀ j * (Θ₁ - Θ₂) i₀ j ≤
            ∑ i : Fin nx, ∑ j : Fin nφ, (Θ₁ - Θ₂) i j * (Θ₁ - Θ₂) i j :=
          Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
            (Finset.mem_univ i₀)
        have hcell : (Θ₁ - Θ₂) i₀ j₀ * (Θ₁ - Θ₂) i₀ j₀ ≤
            ∑ j : Fin nφ, (Θ₁ - Θ₂) i₀ j * (Θ₁ - Θ₂) i₀ j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀)
        calc (Θ₁ i₀ j₀ - Θ₂ i₀ j₀) ^ 2
            = (Θ₁ - Θ₂) i₀ j₀ * (Θ₁ - Θ₂) i₀ j₀ := by simp [sq]
          _ ≤ ∑ i : Fin nx, ∑ j : Fin nφ, (Θ₁ - Θ₂) i j * (Θ₁ - Θ₂) i j := hcell.trans hrow
      nlinarith [abs_nonneg (Θ₁ i₀ j₀ - Θ₂ i₀ j₀), norm_nonneg (Θ₁ - Θ₂),
        sq_abs (Θ₁ i₀ j₀ - Θ₂ i₀ j₀)]
    have hdiff : |Θ₁ i₀ j₀ - Θ₂ i₀ j₀| = R + 1 := by
      simp only [Θ₁, Θ₂, Matrix.of_apply, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_pos (by linarith)
    linarith
  by_contra htop
  have hlt := hgt (ProbabilityTheory.smeDiameter U).toReal ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal htop] at hlt
  exact lt_irrefl _ hlt

private lemma covMatrix_map_const_smul {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) :
    TauCeti.covMatrix (P.map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x)) =
      (c ^ 2) • TauCeti.covMatrix P := by
  have hsmul_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) :=
    measurable_const_smul c
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.smul_apply, TauCeti.covMatrix_apply, smul_eq_mul]
  have hci : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i)
      (P.map (fun x ↦ c • x)) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.aestronglyMeasurable
  have hcj : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j)
      (P.map (fun x ↦ c • x)) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.aestronglyMeasurable
  rw [ProbabilityTheory.covariance_map hci hcj hsmul_meas.aemeasurable]
  simp only [Function.comp_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.covariance, integral_const_mul]
  rw [← integral_const_mul (c ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private lemma isSemiContinuous_map_const_smul {n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    {c : ℝ} (hc : c ≠ 0) (hP : P.IsSemiContinuous volume) :
    (P.map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x)).IsSemiContinuous volume := by
  refine hP.map_of_ac (measurable_const_smul c) fun t _ ht0 ↦ ?_
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) ⁻¹' t = c⁻¹ • t := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc)]
  rw [hpre, Measure.addHaar_smul volume c⁻¹ t, ht0, mul_zero]

private lemma scaled_process_assumptions {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {σ κ b c : ℝ} (hc : 0 < c)
    (hmeas : ∀ t, Measurable (X t)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib (X t) (X 0) μ μ)
    (hmean : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hcov : ∀ t, (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ TauCeti.covMatrix (μ.map (X t)))
    (hsubg : ∀ t (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, X t ω⟫_ℝ) ⟨κ ^ 2, sq_nonneg κ⟩ μ)
    (hbnd : ∀ t, ∀ᵐ ω ∂μ, ‖(X t ω).ofLp‖ ≤ b)
    (hsc : ∀ t, (μ.map (X t)).IsSemiContinuous volume) :
    (∀ t, Measurable (fun ω ↦ c • X t ω)) ∧
    (ProbabilityTheory.iIndepFun (fun t ω ↦ c • X t ω) μ ∧
      ∀ t, ProbabilityTheory.IdentDistrib (fun ω ↦ c • X t ω) (fun ω ↦ c • X 0 ω) μ μ) ∧
    (∀ t, ∫ ω, c • X t ω ∂μ = 0) ∧
    (∀ t, ((c * σ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.covMatrix (μ.map (fun ω ↦ c • X t ω))) ∧
    (∀ t (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, c • X t ω⟫_ℝ)
        ⟨(c * κ) ^ 2, sq_nonneg (c * κ)⟩ μ) ∧
    (∀ t, ∀ᵐ ω ∂μ, ‖(c • X t ω).ofLp‖ ≤ c * b) ∧
    (∀ t, (μ.map (fun ω ↦ c • X t ω)).IsSemiContinuous volume) := by
  refine ⟨fun t ↦ (hmeas t).const_smul c,
    ⟨hind.comp (fun _ x ↦ c • x) (fun _ ↦ measurable_const_smul c),
      fun t ↦ (hident t).comp (measurable_const_smul c)⟩,
    fun t ↦ by rw [integral_smul, hmean t, smul_zero],
    fun t ↦ ?_, fun t u hu ↦ ?_,
    fun t ↦ (hbnd t).mono fun ω hω ↦ ?_, fun t ↦ ?_⟩
  · have hmap : μ.map (fun ω ↦ c • X t ω) =
        (μ.map (X t)).map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) :=
      (Measure.map_map (measurable_const_smul c) (hmeas t)).symm
    have : IsProbabilityMeasure (μ.map (X t)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas t).aemeasurable).mpr inferInstance
    rw [hmap, covMatrix_map_const_smul c, Matrix.le_iff]
    have hdiff : (c ^ 2) • TauCeti.covMatrix (μ.map (X t)) -
        ((c * σ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (c ^ 2) • (TauCeti.covMatrix (μ.map (X t)) -
          (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [mul_pow, mul_smul, ← smul_sub]
    rw [hdiff]
    exact (Matrix.le_iff.mp (hcov t)).smul (sq_nonneg c)
  · have hsub := (hsubg t u hu).const_mul c
    have heq : (fun ω ↦ ⟪u, c • X t ω⟫_ℝ) = (fun ω ↦ c * ⟪u, X t ω⟫_ℝ) := by
      funext ω; exact real_inner_smul_right u (X t ω) c
    have hparam : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) * ⟨κ ^ 2, sq_nonneg κ⟩ =
        ⟨(c * κ) ^ 2, sq_nonneg (c * κ)⟩ := Subtype.ext (by simp [mul_pow])
    rwa [heq, ← hparam]
  · rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hω hc.le
  · have hmap : μ.map (fun ω ↦ c • X t ω) =
        (μ.map (X t)).map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) :=
      (Measure.map_map (measurable_const_smul c) (hmeas t)).symm
    rw [hmap]
    exact isSemiContinuous_map_const_smul hc.ne' (hsc t)

/-- Positive scalar rescaling of process and exploration noise preserves
`SatisfiesNoiseAssumptions` with proportionally scaled covariance lower bounds, sub-Gaussian
proxies, and $\ell^\infty$ bounds. -/
theorem satisfiesNoiseAssumptions_smul {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max cw cη : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hcw : 0 < cw) (hcη : 0 < cη) :
    SatisfiesNoiseAssumptions μ (fun t ω ↦ cw • w t ω) (fun t ω ↦ cη • η t ω)
      (cw * σ_w) (cη * σ_η) (cw * κ_w) (cη * κ_η) (cw * w_max) (cη * η_max) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := scaled_process_assumptions hcw
    h.measurable_w h.iIndepFun_w h.identDistrib_w h.integral_w_eq_zero
    h.covMatrix_w_ge h.hasSubgaussianMGF_w h.ae_norm_w_le h.isSemiContinuous_w
  obtain ⟨hη1, hη2, hη3, hη4, hη5, hη6, hη7⟩ := scaled_process_assumptions hcη
    h.measurable_η h.iIndepFun_η h.identDistrib_η h.integral_η_eq_zero
    h.covMatrix_η_ge h.hasSubgaussianMGF_η h.ae_norm_η_le h.isSemiContinuous_η
  have hm1 : Measurable (fun f : ℕ → EuclideanSpace ℝ (Fin nx) ↦ fun t ↦ cw • f t) :=
    Measurable.of_eval fun t ↦ (measurable_const_smul cw).comp (measurable_pi_apply t)
  have hm2 : Measurable (fun f : ℕ → EuclideanSpace ℝ (Fin nu) ↦ fun t ↦ cη • f t) :=
    Measurable.of_eval fun t ↦ (measurable_const_smul cη).comp (measurable_pi_apply t)
  rw [satisfiesNoiseAssumptions_iff]
  exact ⟨⟨hw1, hη1⟩, hw2, hη2, h.indepFun_w_η.comp hm1 hm2,
    ⟨mul_pos hcw h.σ_w_pos, mul_pos hcη h.σ_η_pos,
      mul_nonneg hcw.le h.κ_w_nonneg, mul_nonneg hcη.le h.κ_η_nonneg⟩,
    ⟨hw3, hη3⟩, hw4, hη4, hw5, hη5,
    ⟨mul_nonneg hcw.le h.w_max_nonneg, mul_nonneg hcη.le h.η_max_nonneg, hw6, hη6⟩,
    ⟨hw7, hη7⟩⟩

private lemma contDiff_euclidean_of_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin m, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (f x).ofLp i)) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  have hsum : f = fun z ↦ ∑ i : Fin m,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
        ((f z).ofLp i) := by
    ext z i; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦
    (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ))).contDiff).comp (hf i)

end UnidentifiabilityAndScaling

/-! ### 2. Smooth Non-Analytic Bounded-Noise Counterexample -/

section SmoothNonAnalyticCounterexample

/-- Standard smooth non-analytic transition function $f(x) = e^{-1/x^2}$ for $x > 0$ and
$f(x) = 0$ for $x \le 0$. -/
def smoothNonAnalyticStep (x : ℝ) : ℝ := Real.expNegInvSq x

/-- Definitional unfolding of `smoothNonAnalyticStep`. -/
theorem smoothNonAnalyticStep_def (x : ℝ) :
    smoothNonAnalyticStep x = Real.expNegInvSq x := by rfl

/-- `smoothNonAnalyticStep` vanishes for all $x \le 0$. -/
theorem smoothNonAnalyticStep_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    smoothNonAnalyticStep x = 0 := Real.expNegInvSq_of_nonpos hx

/-- `smoothNonAnalyticStep` vanishes at $0$. -/
@[simp, grind =] theorem smoothNonAnalyticStep_zero : smoothNonAnalyticStep 0 = 0 :=
  Real.expNegInvSq_zero

/-- `smoothNonAnalyticStep` is strictly positive for $x > 0$. -/
theorem smoothNonAnalyticStep_pos {x : ℝ} (hx : 0 < x) :
    0 < smoothNonAnalyticStep x := Real.expNegInvSq_pos hx

/-- `smoothNonAnalyticStep` is everywhere nonnegative. -/
theorem smoothNonAnalyticStep_nonneg (x : ℝ) : 0 ≤ smoothNonAnalyticStep x :=
  Real.expNegInvSq_nonneg x

/-- `smoothNonAnalyticStep` is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem smoothNonAnalyticStep_lt_one (x : ℝ) : smoothNonAnalyticStep x < 1 :=
  Real.expNegInvSq_lt_one x

/-- `smoothNonAnalyticStep` is infinitely differentiable ($C^\infty$) everywhere on $\mathbb{R}$. -/
theorem contDiff_smoothNonAnalyticStep : ContDiff ℝ (⊤ : ℕ∞) smoothNonAnalyticStep :=
  Real.contDiff_expNegInvSq

/-- `smoothNonAnalyticStep` is not real-analytic at $x = 0$. -/
theorem not_analyticAt_smoothNonAnalyticStep_zero :
    ¬ AnalyticAt ℝ smoothNonAnalyticStep 0 := by
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hy_mem : -r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hx_mem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hzero_nhds : smoothNonAnalyticStep =ᶠ[𝓝 (-r / 2)] 0 := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : (-r / 2 : ℝ) < 0)] with y hy
    exact smoothNonAnalyticStep_of_nonpos (le_of_lt hy)
  have hball' : AnalyticOnNhd ℝ smoothNonAnalyticStep (Metric.ball (0 : ℝ) r) := hball
  exact (smoothNonAnalyticStep_pos (by linarith : (0 : ℝ) < r / 2)).ne'
    (hball'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℝ) r).isPreconnected hy_mem hzero_nhds hx_mem)

/-- Feature map $\phi(x, u) = (f(x - 4), u)^\intercal \in \mathbb{R}^2$ for the one-dimensional
smooth non-analytic counterexample system. -/
def nonAnalyticCounterexampleFeatures
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![smoothNonAnalyticStep (z.1.ofLp 0 - 4), z.2.ofLp 0]

/-- Unapplied definitional unfolding of `nonAnalyticCounterexampleFeatures`. -/
theorem nonAnalyticCounterexampleFeatures_def :
    nonAnalyticCounterexampleFeatures = fun z ↦
      WithLp.toLp 2 ![smoothNonAnalyticStep (z.1.ofLp 0 - 4), z.2.ofLp 0] := by rfl

/-- First component $\phi_0(x, u) = f(x - 4)$ of `nonAnalyticCounterexampleFeatures`. -/
@[simp, grind =] theorem nonAnalyticCounterexampleFeatures_ofLp_zero
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (nonAnalyticCounterexampleFeatures z).ofLp 0 = smoothNonAnalyticStep (z.1.ofLp 0 - 4) := by rfl

/-- Second component $\phi_1(x, u) = u$ of `nonAnalyticCounterexampleFeatures`. -/
@[simp, grind =] theorem nonAnalyticCounterexampleFeatures_ofLp_one
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (nonAnalyticCounterexampleFeatures z).ofLp 1 = z.2.ofLp 0 := by rfl

/-- `nonAnalyticCounterexampleFeatures` vanishes at $(0, 0)$. -/
@[simp, grind =] theorem nonAnalyticCounterexampleFeatures_zero :
    nonAnalyticCounterexampleFeatures 0 = 0 := by
  ext i; fin_cases i
  · simpa using smoothNonAnalyticStep_of_nonpos (by norm_num : (0 : ℝ) - 4 ≤ 0)
  · simp

/-- The two feature components $(f(x - 4), u)$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_nonAnalyticCounterexampleFeatures :
    LinearIndependent ℝ (fun (i : Fin 2) z ↦ (nonAnalyticCounterexampleFeatures z).ofLp i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ x u : ℝ,
      c 0 * smoothNonAnalyticStep (x - 4) + c 1 * u = 0 := fun x u ↦ by
    have h := congrFun hc (WithLp.toLp 2 ![x], WithLp.toLp 2 ![u])
    simp [Fin.sum_univ_two] at h
    linarith
  have hc1 : c 1 = 0 := by
    have h := eval_at 0 1
    rw [smoothNonAnalyticStep_of_nonpos (by norm_num)] at h
    linarith
  have hc0 : c 0 = 0 := by
    have h := eval_at 5 0
    simp only [mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (smoothNonAnalyticStep_pos (by norm_num)).ne'
  intro i; fin_cases i <;> assumption

/-- Parameter matrix $\Theta(a, b) = (a, b) \in \mathbb{R}^{1 \times 2}$ for the one-dimensional
smooth non-analytic counterexample. -/
def nonAnalyticCounterexampleTheta (a b : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![a, b]]

/-- Definitional unfolding of `nonAnalyticCounterexampleTheta`. -/
theorem nonAnalyticCounterexampleTheta_def (a b : ℝ) :
    nonAnalyticCounterexampleTheta a b = Matrix.of ![![a, b]] := by rfl

/-- One-dimensional smooth non-analytic LPN system $x_{t+1} = f(x_t - 4) + u_t + w_t$ with
$a_* = b_* = 1$. -/
def nonAnalyticCounterexampleSys : LPNSystem 1 1 2 where
  Θ_star := nonAnalyticCounterexampleTheta 1 1
  φ := nonAnalyticCounterexampleFeatures
  equilibrium := by simp
  features_linIndep := linearIndependent_nonAnalyticCounterexampleFeatures

/-- Parameter matrix of `nonAnalyticCounterexampleSys`. -/
@[simp, grind =] theorem nonAnalyticCounterexampleSys_Θ_star :
    nonAnalyticCounterexampleSys.Θ_star = nonAnalyticCounterexampleTheta 1 1 := by rfl

/-- Feature map of `nonAnalyticCounterexampleSys`. -/
@[simp, grind =] theorem nonAnalyticCounterexampleSys_φ :
    nonAnalyticCounterexampleSys.φ = nonAnalyticCounterexampleFeatures := by rfl

/-- Scalar step equation $x_{t+1} = f(x_t - 4) + u_t + w_t$ of `nonAnalyticCounterexampleSys`. -/
theorem nonAnalyticCounterexampleSys_step_ofLp_zero
    (x u w : EuclideanSpace ℝ (Fin 1)) :
    (nonAnalyticCounterexampleSys.step x u w).ofLp 0 =
      smoothNonAnalyticStep (x.ofLp 0 - 4) + u.ofLp 0 + w.ofLp 0 := by
  simp only [LPNSystem.step_apply, nonAnalyticCounterexampleSys_Θ_star,
    nonAnalyticCounterexampleSys_φ, WithLp.ofLp_add, Pi.add_apply]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [nonAnalyticCounterexampleTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `nonAnalyticCounterexampleFeatures` is infinitely differentiable ($C^\infty$) everywhere on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem contDiff_nonAnalyticCounterexampleFeatures :
    ContDiff ℝ (⊤ : ℕ∞) nonAnalyticCounterexampleFeatures := by
  refine contDiff_euclidean_of_coord fun i ↦ ?_
  let px : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let pu : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  fin_cases i
  · exact contDiff_smoothNonAnalyticStep.comp (px.contDiff.sub contDiff_const)
  · exact pu.contDiff

/-- `nonAnalyticCounterexampleFeatures` violates `HasRealAnalyticFeatures` because its first
component is not real-analytic at $(4, 0)$. -/
theorem not_hasRealAnalyticFeatures_nonAnalyticCounterexampleFeatures :
    ¬ HasRealAnalyticFeatures nonAnalyticCounterexampleFeatures := by
  intro h
  have h0 := (hasRealAnalyticFeatures_iff.mp h) 0
  let embed : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (WithLp.toLp 2 ![t + 4], 0)
  have hembed_an : AnalyticOnNhd ℝ embed Set.univ := by
    intro t _
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.prod
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)) 0
    have heq : embed = fun s ↦ L s + (WithLp.toLp 2 ![4], 0) := by
      ext s i
      · fin_cases i; simp [embed, L, add_comm]
      · fin_cases i; simp [embed, L]
    rw [heq]
    exact (L.analyticAt t).add analyticAt_const
  have hcomp : AnalyticOnNhd ℝ (fun t : ℝ ↦ (nonAnalyticCounterexampleFeatures (embed t)).ofLp 0)
      Set.univ :=
    fun t _ ↦ (h0 (embed t) trivial).comp (hembed_an t trivial)
  have hfun : (fun t : ℝ ↦ (nonAnalyticCounterexampleFeatures (embed t)).ofLp 0) =
      smoothNonAnalyticStep := by
    ext t; simp [embed]
  rw [hfun] at hcomp
  exact not_analyticAt_smoothNonAnalyticStep_zero (hcomp 0 trivial)

/-- `nonAnalyticCounterexampleSys` satisfies `SatisfiesOpenLoopLISS` with radii $\eta_{\max} = 2$
and $w_{\max} = 1$. -/
theorem satisfiesOpenLoopLISS_nonAnalyticCounterexampleSys :
    SatisfiesOpenLoopLISS nonAnalyticCounterexampleSys 2 1 := by
  rw [satisfiesOpenLoopLISS_iff]
  refine ⟨1, 2, fun r t ↦ 1 * r * Real.exp (-(1 : ℝ) * t), fun r ↦ 2 * r,
    zero_lt_one, by norm_num, by norm_num,
    ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, ODE.isClassK_mul_left (by norm_num),
    fun x₀ η w hx₀ hd t ↦ ?_⟩
  let Dsup : ℝ := ⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ ‖(combineDisturbance (η s) (w s)).ofLp‖) :=
    ⟨2, by rintro _ ⟨s, rfl⟩; exact hd s⟩
  have hDsup_nonneg : 0 ≤ Dsup := (norm_nonneg _).trans (le_ciSup hbdd 0)
  have hDsup_le : Dsup ≤ 2 := ciSup_le hd
  have hbound : ∀ k : ℕ,
      ‖nonAnalyticCounterexampleSys.trajectory x₀ η w k‖ ≤
        (if k = 0 then ‖x₀‖ else 2 * Dsup) ∧
      ‖nonAnalyticCounterexampleSys.trajectory x₀ η w k‖ ≤ 4 := by
    intro k
    induction k with
    | zero =>
      simp only [LPNSystem.trajectory_zero, ↓reduceIte]
      exact ⟨le_rfl, hx₀.trans (by norm_num)⟩
    | succ k ih =>
      have hk4 : (nonAnalyticCounterexampleSys.trajectory x₀ η w k).ofLp 0 ≤ 4 := by
        have h1 : |(nonAnalyticCounterexampleSys.trajectory x₀ η w k).ofLp 0| ≤
            ‖nonAnalyticCounterexampleSys.trajectory x₀ η w k‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (nonAnalyticCounterexampleSys.trajectory x₀ η w k) 0
        exact (le_abs_self _).trans (h1.trans ih.2)
      have hf0 : smoothNonAnalyticStep
          ((nonAnalyticCounterexampleSys.trajectory x₀ η w k).ofLp 0 - 4) = 0 :=
        smoothNonAnalyticStep_of_nonpos (sub_nonpos.mpr hk4)
      have hstep_eq : (nonAnalyticCounterexampleSys.trajectory x₀ η w (k + 1)).ofLp 0 =
          (η k).ofLp 0 + (w k).ofLp 0 := by
        rw [LPNSystem.trajectory_succ, nonAnalyticCounterexampleSys_step_ofLp_zero, hf0, zero_add]
      have hηk : |(η k).ofLp 0| ≤ Dsup := by
        have h1 : ‖(η k).ofLp 0‖ ≤ ‖(η k).ofLp‖ := norm_le_pi_norm (η k).ofLp 0
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (((le_max_left _ _).trans_eq
          (norm_ofLp_combineDisturbance (η k) (w k)).symm).trans (le_ciSup hbdd k))
      have hwk : |(w k).ofLp 0| ≤ Dsup := by
        have h1 : ‖(w k).ofLp 0‖ ≤ ‖(w k).ofLp‖ := norm_le_pi_norm (w k).ofLp 0
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (((le_max_right _ _).trans_eq
          (norm_ofLp_combineDisturbance (η k) (w k)).symm).trans (le_ciSup hbdd k))
      have habs : |(η k).ofLp 0 + (w k).ofLp 0| ≤ 2 * Dsup :=
        (abs_add_le _ _).trans (by linarith)
      have hnorm_succ : ‖nonAnalyticCounterexampleSys.trajectory x₀ η w (k + 1)‖ ≤ 2 * Dsup := by
        rw [EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, hstep_eq, Real.sqrt_sq_eq_abs]
        exact habs
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨hnorm_succ, hnorm_succ.trans (by linarith)⟩
  obtain ⟨ht_bound, _⟩ := hbound t
  cases t with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, one_mul] at *
    linarith [hDsup_nonneg]
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte] at ht_bound
    have hexp_nonneg : 0 ≤ 1 * ‖x₀‖ * Real.exp (-(1 : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
      positivity
    linarith

/-- Process noise $w_t \sim \mathrm{Uniform}([-1, 1])$ for the Section 6.1 counterexample. -/
def nonAnalyticProcessNoise (t : ℕ) (ω : UniformNoiseSampleSpace 1 1) :
    EuclideanSpace ℝ (Fin 1) := uniformProcessNoise 1 1 t ω

/-- Unapplied definitional unfolding of `nonAnalyticProcessNoise`. -/
theorem nonAnalyticProcessNoise_def :
    nonAnalyticProcessNoise = uniformProcessNoise 1 1 := by rfl

/-- Evaluation of `nonAnalyticProcessNoise`. -/
@[simp, grind =] theorem nonAnalyticProcessNoise_apply (t : ℕ) (ω : UniformNoiseSampleSpace 1 1) :
    nonAnalyticProcessNoise t ω = ω.1 t := by simp [nonAnalyticProcessNoise]

/-- Exploration noise $u_t = \eta_t \sim \mathrm{Uniform}([-2, 2])$ for the Section 6.1
counterexample. -/
def nonAnalyticExplorationNoise (t : ℕ) (ω : UniformNoiseSampleSpace 1 1) :
    EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • uniformExplorationNoise 1 1 t ω

/-- Unapplied definitional unfolding of `nonAnalyticExplorationNoise`. -/
theorem nonAnalyticExplorationNoise_def :
    nonAnalyticExplorationNoise = fun t ω ↦ (2 : ℝ) • uniformExplorationNoise 1 1 t ω := by rfl

/-- Evaluation of `nonAnalyticExplorationNoise`. -/
@[simp, grind =] theorem nonAnalyticExplorationNoise_apply (t : ℕ)
    (ω : UniformNoiseSampleSpace 1 1) :
    nonAnalyticExplorationNoise t ω = (2 : ℝ) • ω.2 t := by simp [nonAnalyticExplorationNoise]

/-- The noise processes `nonAnalyticProcessNoise` and `nonAnalyticExplorationNoise` satisfy
`SatisfiesNoiseAssumptions` with $w_{\max} = 1$ and $\eta_{\max} = 2$. -/
theorem satisfiesNoiseAssumptions_nonAnalyticNoise :
    SatisfiesNoiseAssumptions (uniformNoiseMeasure 1 1)
      nonAnalyticProcessNoise nonAnalyticExplorationNoise
      (1 / 2) 1 1 2 1 2 := by
  have hbase := satisfiesNoiseAssumptions_uniformNoise 1 1
  have hscaled := satisfiesNoiseAssumptions_smul hbase zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have hw_eq : (fun t ω ↦ (1 : ℝ) • uniformProcessNoise 1 1 t ω) = nonAnalyticProcessNoise := by
    ext t ω : 3; simp
  have hη_eq : (fun t ω ↦ (2 : ℝ) • uniformExplorationNoise 1 1 t ω) =
      nonAnalyticExplorationNoise := rfl
  rw [hw_eq, hη_eq] at hscaled
  simpa using hscaled

/-- Along any open-loop trajectory with $|w_t| \le 1$ and $|\eta_t| \le 2$, the state satisfies
$x_t \le 3$ for all $t \ge 0$. -/
theorem nonAnalyticCounterexampleSys_trajectory_le_three
    {w η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, ‖(w t).ofLp‖ ≤ 1) (hη : ∀ t, ‖(η t).ofLp‖ ≤ 2) (t : ℕ) :
    (nonAnalyticCounterexampleSys.openLoopTrajectory w η t).ofLp 0 ≤ 3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [LPNSystem.openLoopTrajectory_succ, nonAnalyticCounterexampleSys_step_ofLp_zero,
      smoothNonAnalyticStep_of_nonpos (by linarith)]
    have hw_t : (w t).ofLp 0 ≤ 1 := by
      have h1 : ‖(w t).ofLp 0‖ ≤ ‖(w t).ofLp‖ := norm_le_pi_norm (w t).ofLp 0
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (hw t))
    have hη_t : (η t).ofLp 0 ≤ 2 := by
      have h1 : ‖(η t).ofLp 0‖ ≤ ‖(η t).ofLp‖ := norm_le_pi_norm (η t).ofLp 0
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (hη t))
    linarith

/-- Almost surely under `uniformNoiseMeasure 1 1`, $x_t \le 3$ for all $t \ge 0$. -/
theorem ae_nonAnalyticCounterexampleSys_trajectory_le_three :
    ∀ᵐ ω ∂uniformNoiseMeasure 1 1, ∀ t : ℕ,
      (nonAnalyticCounterexampleSys.openLoopTrajectory
        (fun s ↦ nonAnalyticProcessNoise s ω)
        (fun s ↦ nonAnalyticExplorationNoise s ω) t).ofLp 0 ≤ 3 := by
  filter_upwards [satisfiesNoiseAssumptions_nonAnalyticNoise.ae_forall_norm_le] with ω hω t
  exact nonAnalyticCounterexampleSys_trajectory_le_three (fun s ↦ (hω s).1) (fun s ↦ (hω s).2) t

/-- **LSE unidentifiability in Section 6.1**: whenever $|w_t| \le 1$ and $|\eta_t| \le 2$, the
minimum-norm LSE assigns $0$ to $a_*$ for every horizon $T$ (leaving estimation error
$|\hat{a}_T - a_*| = 1$), and replacing the $a$-entry of any least-squares estimator $\hat{\Theta}$
by any $a \in \mathbb{R}$ yields another exact least-squares estimator. -/
theorem nonAnalyticCounterexample_lse_unidentifiable
    {w η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, ‖(w t).ofLp‖ ≤ 1) (hη : ∀ t, ‖(η t).ofLp‖ ≤ 2) (T : ℕ) :
    let x := nonAnalyticCounterexampleSys.openLoopTrajectory w η
    let z := nonAnalyticCounterexampleSys.openLoopStateAction w η
    lpnMinNormLSE nonAnalyticCounterexampleFeatures z x T 0 0 = 0 ∧
      (∀ (Θ_hat : Matrix (Fin 1) (Fin 2) ℝ) (a : ℝ),
        IsLPNLeastSquaresEstimator nonAnalyticCounterexampleFeatures z x T
          (nonAnalyticCounterexampleTheta a (Θ_hat 0 1)) ↔
          IsLPNLeastSquaresEstimator nonAnalyticCounterexampleFeatures z x T Θ_hat) ∧
      (∀ a : ℝ, IsLPNLeastSquaresEstimator nonAnalyticCounterexampleFeatures z x T
        (nonAnalyticCounterexampleTheta a
          (lpnMinNormLSE nonAnalyticCounterexampleFeatures z x T 0 1))) := by
  intro x z
  have hzero : ∀ t < T, (nonAnalyticCounterexampleFeatures (z t)).ofLp 0 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, nonAnalyticCounterexampleFeatures_ofLp_zero]
    exact smoothNonAnalyticStep_of_nonpos
      (by linarith [nonAnalyticCounterexampleSys_trajectory_le_three hw hη t])
  have hiff : ∀ (Θ_hat : Matrix (Fin 1) (Fin 2) ℝ) (a : ℝ),
      IsLPNLeastSquaresEstimator nonAnalyticCounterexampleFeatures z x T
        (nonAnalyticCounterexampleTheta a (Θ_hat 0 1)) ↔
        IsLPNLeastSquaresEstimator nonAnalyticCounterexampleFeatures z x T Θ_hat :=
    fun Θ_hat a ↦ isLPNLeastSquaresEstimator_update_col_of_feature_eq_zero hzero fun i j hj ↦ by
      fin_cases i; fin_cases j
      · exact absurd rfl hj
      · rfl
  refine ⟨lpnMinNormLSE_col_eq_zero_of_feature_eq_zero _ _ _ T hzero 0, hiff, fun a ↦ ?_⟩
  exact (hiff _ a).mpr (isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ T)

/-- **SME unidentifiability in Section 6.1**: whenever $|w_t| \le 1$ and $|\eta_t| \le 2$, the
SME uncertainty set contains $(a, 1)$ for every $a \in \mathbb{R}$ and has infinite Frobenius
diameter (`⊤`) for every horizon $T$. -/
theorem nonAnalyticCounterexample_sme_unidentifiable
    {w η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, ‖(w t).ofLp‖ ≤ 1) (hη : ∀ t, ‖(η t).ofLp‖ ≤ 2) (T : ℕ) :
    let x := nonAnalyticCounterexampleSys.openLoopTrajectory w η
    let z := nonAnalyticCounterexampleSys.openLoopStateAction w η
    let U := ProbabilityTheory.smeUncertaintySet
      (fun t ↦ nonAnalyticCounterexampleFeatures (z t)) (fun t ↦ x (t + 1)) 1 T
    (∀ a : ℝ, nonAnalyticCounterexampleTheta a 1 ∈ U) ∧
      ProbabilityTheory.smeDiameter U = ⊤ := by
  intro x z U
  have hzero : ∀ t < T, (nonAnalyticCounterexampleFeatures (z t)).ofLp 0 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, nonAnalyticCounterexampleFeatures_ofLp_zero]
    exact smoothNonAnalyticStep_of_nonpos
      (by linarith [nonAnalyticCounterexampleSys_trajectory_le_three hw hη t])
  have hstar_mem : nonAnalyticCounterexampleSys.Θ_star ∈ U := by
    refine ProbabilityTheory.mem_smeUncertaintySet_of_noise_le (fun t _ ↦ ?_) (fun t _ ↦ hw t)
    simp [x, z, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
  have hmem : ∀ a : ℝ, nonAnalyticCounterexampleTheta a 1 ∈ U := fun a ↦ by
    have hcol : ∀ (i : Fin 1) (j : Fin 2), j ≠ 0 →
        nonAnalyticCounterexampleTheta a 1 i j = nonAnalyticCounterexampleSys.Θ_star i j := by
      intro i j hj
      fin_cases i; fin_cases j
      · exact absurd rfl hj
      · rfl
    exact (mem_smeUncertaintySet_update_col_of_feature_eq_zero hzero hcol).mpr hstar_mem
  refine ⟨hmem, smeDiameter_eq_top_of_update_col_mem (Θ := nonAnalyticCounterexampleSys.Θ_star)
    0 0 fun a ↦ ?_⟩
  have heq : (Matrix.of fun (i : Fin 1) (j : Fin 2) ↦
      if j = 0 then (if i = 0 then a else nonAnalyticCounterexampleSys.Θ_star i 0)
      else nonAnalyticCounterexampleSys.Θ_star i j) = nonAnalyticCounterexampleTheta a 1 := by
    ext i j; fin_cases i; fin_cases j <;> rfl
  rw [heq]
  exact hmem a

end SmoothNonAnalyticCounterexample

/-! ### 3. Multi-Dimensional Gaussian Exponential-Tail Counterexample -/

section GaussianCounterexample

/-- Feature map $\phi(x, u) = (f(\|x\|_2 - n_x), u_1, \dots, u_{n_x})^\intercal \in
\mathbb{R}^{n_x + 1}$ for the multi-dimensional Gaussian counterexample. -/
def gaussianCounterexampleFeatures (nx : ℕ)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin (nx + 1)) :=
  WithLp.toLp 2 (Fin.cases (smoothNonAnalyticStep (‖z.1‖ - (nx : ℝ))) (fun i ↦ z.2.ofLp i))

/-- Unapplied definitional unfolding of `gaussianCounterexampleFeatures`. -/
theorem gaussianCounterexampleFeatures_def (nx : ℕ) :
    gaussianCounterexampleFeatures nx = fun z ↦
      WithLp.toLp 2
        (Fin.cases (smoothNonAnalyticStep (‖z.1‖ - (nx : ℝ))) (fun i ↦ z.2.ofLp i)) := by rfl

/-- First feature component $\phi_0(x, u) = f(\|x\|_2 - n_x)$. -/
@[simp, grind =] theorem gaussianCounterexampleFeatures_ofLp_zero (nx : ℕ)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx)) :
    (gaussianCounterexampleFeatures nx z).ofLp 0 =
      smoothNonAnalyticStep (‖z.1‖ - (nx : ℝ)) := by rfl

/-- Input feature component $\phi_{i+1}(x, u) = u_i$ for $i \in \mathrm{Fin}\ n_x$. -/
@[simp, grind =] theorem gaussianCounterexampleFeatures_ofLp_succ (nx : ℕ)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx)) (i : Fin nx) :
    (gaussianCounterexampleFeatures nx z).ofLp i.succ = z.2.ofLp i := by rfl

/-- `gaussianCounterexampleFeatures nx` vanishes at $(0, 0)$. -/
@[simp, grind =] theorem gaussianCounterexampleFeatures_zero (nx : ℕ) :
    gaussianCounterexampleFeatures nx 0 = 0 := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using smoothNonAnalyticStep_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg nx))
  · simp

/-- Parameter matrix $\Theta(a, b) = (a \mathbf{1}_{n_x} \mid b I_{n_x}) \in
\mathbb{R}^{n_x \times (n_x + 1)}$. -/
def gaussianCounterexampleTheta (nx : ℕ) (a b : ℝ) : Matrix (Fin nx) (Fin (nx + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases a (fun k ↦ if i = k then b else 0) j

/-- Definitional unfolding of `gaussianCounterexampleTheta`. -/
theorem gaussianCounterexampleTheta_def (nx : ℕ) (a b : ℝ) :
    gaussianCounterexampleTheta nx a b =
      Matrix.of fun i j ↦ Fin.cases a (fun k ↦ if i = k then b else 0) j := by rfl

/-- First column of `gaussianCounterexampleTheta nx a b`. -/
@[simp, grind =] theorem gaussianCounterexampleTheta_apply_zero (nx : ℕ) (a b : ℝ) (i : Fin nx) :
    gaussianCounterexampleTheta nx a b i 0 = a := by rfl

/-- Remaining columns of `gaussianCounterexampleTheta nx a b`. -/
@[simp, grind =] theorem gaussianCounterexampleTheta_apply_succ (nx : ℕ) (a b : ℝ)
    (i k : Fin nx) :
    gaussianCounterexampleTheta nx a b i k.succ = if i = k then b else 0 := by rfl

/-- The $(n_x + 1)$ scalar feature functions of `gaussianCounterexampleFeatures nx` are linearly
independent over $\mathbb{R}$ for every $n_x \ge 1$. -/
theorem linearIndependent_gaussianCounterexampleFeatures (nx : ℕ) (hnx : 1 ≤ nx) :
    LinearIndependent ℝ
      (fun (j : Fin (nx + 1)) z ↦ (gaussianCounterexampleFeatures nx z).ofLp j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ (x u : EuclideanSpace ℝ (Fin nx)),
      c 0 * smoothNonAnalyticStep (‖x‖ - (nx : ℝ)) +
        ∑ i : Fin nx, c i.succ * u.ofLp i = 0 := fun x u ↦ by
    have h := congrFun hc (x, u)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      gaussianCounterexampleFeatures_ofLp_zero, gaussianCounterexampleFeatures_ofLp_succ,
      Pi.zero_apply] at h
    exact h
  have hc_succ : ∀ k : Fin nx, c k.succ = 0 := fun k ↦ by
    have h := eval_at 0 (EuclideanSpace.single k 1)
    rw [norm_zero, zero_sub,
      smoothNonAnalyticStep_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg nx)), mul_zero,
      zero_add] at h
    have hsum : (∑ i : Fin nx, c i.succ * (EuclideanSpace.single k (1 : ℝ)).ofLp i) = c k.succ := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [EuclideanSpace.single, hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rwa [hsum] at h
  have hc0 : c 0 = 0 := by
    let xBig : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (fun _ : Fin nx ↦ (nx : ℝ) + 1)
    have h := eval_at xBig 0
    simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    have hnorm_gt : (nx : ℝ) < ‖xBig‖ := by
      have hsq : ((nx : ℝ) + 1) ^ 2 ≤ ‖xBig‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [xBig, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        have hnx1 : (1 : ℝ) ≤ (nx : ℝ) := Nat.one_le_cast.mpr hnx
        nlinarith [sq_nonneg ((nx : ℝ) + 1)]
      have hle : (nx : ℝ) + 1 ≤ ‖xBig‖ := by
        nlinarith [norm_nonneg xBig, show (0 : ℝ) ≤ (nx : ℝ) + 1 by positivity]
      linarith
    exact (mul_eq_zero.mp h).resolve_right (smoothNonAnalyticStep_pos (sub_pos.mpr hnorm_gt)).ne'
  intro j
  exact Fin.cases hc0 hc_succ j

/-- Multi-dimensional Gaussian counterexample LPN system
$x_{t+1} = a_* f(\|x_t\|_2 - n_x) \mathbf{1}_{n_x} + b_* u_t + w_t$ with $a_* = b_* = 1$. -/
def gaussianCounterexampleSys (nx : ℕ) (hnx : 1 ≤ nx) : LPNSystem nx nx (nx + 1) where
  Θ_star := gaussianCounterexampleTheta nx 1 1
  φ := gaussianCounterexampleFeatures nx
  equilibrium := by simp
  features_linIndep := linearIndependent_gaussianCounterexampleFeatures nx hnx

/-- Parameter matrix of `gaussianCounterexampleSys nx hnx`. -/
@[simp, grind =] theorem gaussianCounterexampleSys_Θ_star (nx : ℕ) (hnx : 1 ≤ nx) :
    (gaussianCounterexampleSys nx hnx).Θ_star = gaussianCounterexampleTheta nx 1 1 := by rfl

/-- Feature map of `gaussianCounterexampleSys nx hnx`. -/
@[simp, grind =] theorem gaussianCounterexampleSys_φ (nx : ℕ) (hnx : 1 ≤ nx) :
    (gaussianCounterexampleSys nx hnx).φ = gaussianCounterexampleFeatures nx := by rfl

/-- Vector step equation $x_{t+1} = f(\|x_t\|_2 - n_x) \mathbf{1}_{n_x} + u_t + w_t$ for
`gaussianCounterexampleSys nx hnx`. -/
theorem gaussianCounterexampleSys_step_eq (nx : ℕ) (hnx : 1 ≤ nx)
    (x u w : EuclideanSpace ℝ (Fin nx)) :
    (gaussianCounterexampleSys nx hnx).step x u w =
      (smoothNonAnalyticStep (‖x‖ - (nx : ℝ))) •
        (WithLp.toLp 2 (fun _ : Fin nx ↦ (1 : ℝ))) + u + w := by
  ext i
  simp only [LPNSystem.step_apply, gaussianCounterexampleSys_Θ_star, gaussianCounterexampleSys_φ,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    gaussianCounterexampleTheta_apply_zero, gaussianCounterexampleFeatures_ofLp_zero,
    gaussianCounterexampleTheta_apply_succ, gaussianCounterexampleFeatures_ofLp_succ]
  have hsum : (∑ k : Fin nx, (if i = k then (1 : ℝ) else 0) * u.ofLp k) = u.ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  ring

/-- `gaussianCounterexampleFeatures nx` is infinitely differentiable ($C^\infty$) everywhere on
$\mathbb{R}^{n_x} \times \mathbb{R}^{n_x}$ for every $n_x \ge 1$. -/
theorem contDiff_gaussianCounterexampleFeatures (nx : ℕ) (hnx : 1 ≤ nx) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianCounterexampleFeatures nx) := by
  refine contDiff_euclidean_of_coord fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z.1‖ < 1
    · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin nx)) 1 ×ˢ Set.univ ∈ 𝓝 z :=
        IsOpen.mem_nhds (Metric.isOpen_ball.prod isOpen_univ) ⟨by simpa using hz, trivial⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hball] with p hp
      have hp1 : ‖p.1‖ < (nx : ℝ) := by
        have hnx1 : (1 : ℝ) ≤ (nx : ℝ) := Nat.one_le_cast.mpr hnx
        exact (by simpa using hp.1 : ‖p.1‖ < 1).trans_le hnx1
      exact smoothNonAnalyticStep_of_nonpos (sub_nonpos.mpr hp1.le)
    · push Not at hz
      have hz_ne : z.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hfst : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx) ↦ p.1) z :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx))
          (EuclideanSpace ℝ (Fin nx))).contDiff.contDiffAt
      exact contDiff_smoothNonAnalyticStep.contDiffAt.comp z
        ((hfst.norm ℝ hz_ne).sub contDiffAt_const)
  · exact ((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
        (EuclideanSpace ℝ (Fin nx)))).contDiff

/-- `gaussianCounterexampleFeatures nx` violates `HasRealAnalyticFeatures` for every $n_x \ge 1$. -/
theorem not_hasRealAnalyticFeatures_gaussianCounterexampleFeatures (nx : ℕ) (hnx : 1 ≤ nx) :
    ¬ HasRealAnalyticFeatures (gaussianCounterexampleFeatures nx) := by
  intro h
  have h0 := (hasRealAnalyticFeatures_iff.mp h) 0
  let oneVec : EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (fun _ : Fin nx ↦ (1 : ℝ))
  have hone_norm : ‖oneVec‖ = Real.sqrt nx := by
    rw [EuclideanSpace.norm_eq]; simp [oneVec]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx) :=
    ContinuousLinearMap.prod ((ContinuousLinearMap.id ℝ ℝ).smulRight oneVec) 0
  have hcomp : AnalyticOnNhd ℝ (fun t : ℝ ↦ (gaussianCounterexampleFeatures nx (L t)).ofLp 0)
      Set.univ :=
    fun t _ ↦ (h0 (L t) trivial).comp (L.analyticAt t)
  have hnx_pos : (0 : ℝ) < nx := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hnx)
  have hsqrt_pos : 0 < Real.sqrt nx := Real.sqrt_pos.mpr hnx_pos
  have heq_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.sqrt nx),
      (gaussianCounterexampleFeatures nx (L t)).ofLp 0 = 0 := fun t ht ↦ by
    simp only [gaussianCounterexampleFeatures_ofLp_zero, L, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
    apply smoothNonAnalyticStep_of_nonpos
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, hone_norm]
    have hlt : t * Real.sqrt nx < Real.sqrt nx * Real.sqrt nx :=
      mul_lt_mul_of_pos_right ht.2 hsqrt_pos
    rw [Real.mul_self_sqrt hnx_pos.le] at hlt
    linarith
  have hnhds :
      (fun t : ℝ ↦ (gaussianCounterexampleFeatures nx (L t)).ofLp 0) =ᶠ[𝓝 (Real.sqrt nx / 2)]
        0 := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨half_pos hsqrt_pos, half_lt_self hsqrt_pos⟩ :
        Real.sqrt nx / 2 ∈ Set.Ioo 0 (Real.sqrt nx))] with t ht
    exact heq_Ioo t ht
  have hbig_zero : (gaussianCounterexampleFeatures nx (L (Real.sqrt nx + 1))).ofLp 0 = 0 :=
    hcomp.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hnhds trivial
  have hbig_pos : 0 < (gaussianCounterexampleFeatures nx (L (Real.sqrt nx + 1))).ofLp 0 := by
    simp only [gaussianCounterexampleFeatures_ofLp_zero, L, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq]
    apply smoothNonAnalyticStep_pos
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hone_norm]
    have hgt : Real.sqrt nx * Real.sqrt nx < (Real.sqrt nx + 1) * Real.sqrt nx :=
      mul_lt_mul_of_pos_right (by linarith) hsqrt_pos
    rw [Real.mul_self_sqrt hnx_pos.le] at hgt
    linarith
  exact hbig_pos.ne' hbig_zero

/-- The nonlinear component $f(\|x\|_2 - n_x) \mathbf{1}_{n_x}$ has Euclidean norm at most
$\sqrt{n_x}$. -/
theorem norm_gaussianCounterexample_nonlinear_le (nx : ℕ) (x : EuclideanSpace ℝ (Fin nx)) :
    ‖(smoothNonAnalyticStep (‖x‖ - (nx : ℝ))) •
      (WithLp.toLp 2 (fun _ : Fin nx ↦ (1 : ℝ)))‖ ≤ Real.sqrt nx := by
  rw [norm_smul, Real.norm_of_nonneg (smoothNonAnalyticStep_nonneg _)]
  have hone : ‖(WithLp.toLp 2 (fun _ : Fin nx ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin nx))‖ =
      Real.sqrt nx := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [hone]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg nx) (smoothNonAnalyticStep_lt_one _).le

/-- Reaching the informative region $\|x_{t+1}\|_2 > n_x$ in `gaussianCounterexampleSys nx hnx`
forces $\|u_t + w_t\|_2 > n_x - \sqrt{n_x}$. -/
theorem gaussianCounterexample_informative_imp_norm_add_gt (nx : ℕ) (hnx : 1 ≤ nx)
    (x u w : EuclideanSpace ℝ (Fin nx))
    (hinf : (nx : ℝ) < ‖(gaussianCounterexampleSys nx hnx).step x u w‖) :
    (nx : ℝ) - Real.sqrt nx < ‖u + w‖ := by
  rw [gaussianCounterexampleSys_step_eq, add_assoc] at hinf
  have htri := norm_add_le
    ((smoothNonAnalyticStep (‖x‖ - (nx : ℝ))) • (WithLp.toLp 2 (fun _ : Fin nx ↦ (1 : ℝ))))
    (u + w)
  have hnl := norm_gaussianCounterexample_nonlinear_le nx x
  linarith

/-- At $n_x = 1$, $n_x - \sqrt{n_x} = 0$, so the event $\|u + w\|_2 \ge n_x - \sqrt{n_x}$ has
probability $1$. -/
theorem gaussianCounterexample_prob_eq_one_of_dim_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (u w : Ω → EuclideanSpace ℝ (Fin 1)) :
    μ.real {ω | (1 : ℝ) - Real.sqrt 1 ≤ ‖u ω + w ω‖} = 1 := by
  have huniv : {ω | (1 : ℝ) - Real.sqrt 1 ≤ ‖u ω + w ω‖} = Set.univ := by
    ext ω; simp [norm_nonneg]
  rw [huniv, probReal_univ]

private lemma hasLaw_half_sqrt_two_smul_add_stdGaussian {nx : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u w : Ω → EuclideanSpace ℝ (Fin nx)}
    (hu : HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin nx))) μ)
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ (Fin nx))) μ)
    (hindep : IndepFun u w μ) :
    HasLaw (fun ω ↦ (Real.sqrt 2)⁻¹ • (u ω + w ω))
      (stdGaussian (EuclideanSpace ℝ (Fin nx))) μ := by
  have hsum_meas : AEMeasurable (fun ω ↦ u ω + w ω) μ := hu.aemeasurable.add hw.aemeasurable
  have hchar : charFun (μ.map fun ω ↦ (Real.sqrt 2)⁻¹ • (u ω + w ω)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin nx))) := by
    ext t
    rw [charFun_map_smul_comp hsum_meas,
      hindep.charFun_map_fun_add_eq_mul hu.aemeasurable hw.aemeasurable,
      Pi.mul_apply, hu.map_eq, hw.map_eq, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
    congr 1
    have hnorm : ((‖(Real.sqrt 2)⁻¹ • t‖ ^ 2 : ℝ) : ℂ) = ((‖t‖ ^ 2 : ℝ) : ℂ) / 2 := by
      have hreal : ‖(Real.sqrt 2)⁻¹ • t‖ ^ 2 = ‖t‖ ^ 2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
          mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      exact_mod_cast hreal
    simp only [Complex.ofReal_pow] at hnorm ⊢
    rw [hnorm]
    ring
  exact {
    aemeasurable := hsum_meas.const_smul (Real.sqrt 2)⁻¹
    map_eq := Measure.ext_of_charFun hchar }

private lemma chiSquaredMeasure_Ici_lt_one {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real
      (Set.Ici (((k : ℝ) - Real.sqrt k) ^ 2 / 2)) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  set θ : ℝ := ((k : ℝ) - Real.sqrt k) ^ 2 / 2
  have hθ_pos : 0 < θ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsqrt_lt : Real.sqrt k < (k : ℝ) := by
      have h1 : Real.sqrt k < Real.sqrt ((k : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt hk_pos.le (by nlinarith)
      rwa [Real.sqrt_sq hk_pos.le] at h1
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hsqrt_lt)) (by norm_num)
  have hsupp :
      Set.Ioo (0 : ℝ) θ ⊆ Function.support (TauCeti.Probability.chiSquaredPDF (k : ℝ)) := by
    intro x hx
    rw [Function.mem_support, TauCeti.Probability.chiSquaredPDF_of_nonneg hx.1.le]
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    have hgamma : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.exp_pos _))
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hgamma)
  have hpos_lint : 0 < ∫⁻ x in Set.Ioo (0 : ℝ) θ, TauCeti.Probability.chiSquaredPDF (k : ℝ) x := by
    rw [setLIntegral_pos_iff (TauCeti.Probability.measurable_chiSquaredPDF (k : ℝ)),
      Set.inter_eq_right.mpr hsupp, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hθ_pos
  have hIoo_pos : 0 < (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real (Set.Ioo (0 : ℝ) θ) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk_pos,
      withDensity_apply _ measurableSet_Ioo]
    exact hpos_lint.ne'
  have hsub : Set.Ioo (0 : ℝ) θ ⊆ (Set.Ici θ)ᶜ := fun x hx hge ↦ not_lt.mpr hge hx.2
  have hcompl := probReal_add_probReal_compl
    (μ := TauCeti.Probability.chiSquaredMeasure (k : ℝ)) (s := Set.Ici θ) measurableSet_Ici
  have hle := measureReal_mono hsub
    (measure_ne_top (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) (Set.Ici θ)ᶜ)
  linarith

/-- **Exponential-tail concentration in Remark 1**: there exists a universal constant $c > 0$
such that for every state dimension $n_x \ge 2$ and all independent standard Gaussian vectors
$u, w \sim \mathcal{N}(0, I_{n_x})$,
$\mathbb{P}(\|u + w\|_2 \ge n_x - \sqrt{n_x}) \le e^{-c n_x}$. -/
theorem exists_universal_const_gaussianCounterexample_prob_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (nx : ℕ), 2 ≤ nx →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {u w : Ω → EuclideanSpace ℝ (Fin nx)},
        HasLaw u (stdGaussian (EuclideanSpace ℝ (Fin nx))) μ →
        HasLaw w (stdGaussian (EuclideanSpace ℝ (Fin nx))) μ →
        IndepFun u w μ →
        μ.real {ω | (nx : ℝ) - Real.sqrt nx ≤ ‖u ω + w ω‖} ≤ Real.exp (-c * (nx : ℝ)) := by
  let smallSet : Finset ℕ := Finset.Icc 2 8
  have hsmall_ne : smallSet.Nonempty := ⟨2, by simp [smallSet]⟩
  let cSmall : ℕ → ℝ := fun k ↦
    (1 - (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real
      (Set.Ici (((k : ℝ) - Real.sqrt k) ^ 2 / 2))) / (k : ℝ)
  have hcSmall_pos : ∀ k ∈ smallSet, 0 < cSmall k := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    exact div_pos (sub_pos.mpr (chiSquaredMeasure_Ici_lt_one hk2))
      (Nat.cast_pos.mpr (by omega))
  let c : ℝ := min (1 / 24 : ℝ) (smallSet.inf' hsmall_ne cSmall)
  have hc_pos : 0 < c := lt_min (by norm_num) ((Finset.lt_inf'_iff hsmall_ne).mpr hcSmall_pos)
  refine ⟨c, hc_pos, fun nx hnx Ω _ μ _ u w hu hw hindep ↦ ?_⟩
  have hnx_pos : (0 : ℝ) < (nx : ℝ) := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (nx : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hnx_pos.le
  have hlaw_z := hasLaw_half_sqrt_two_smul_add_stdGaussian hu hw hindep
  have hlaw_sq : HasLaw (fun ω ↦ ‖u ω + w ω‖ ^ 2 / 2)
      (TauCeti.Probability.chiSquaredMeasure (nx : ℝ)) μ := by
    have h1 := hlaw_z.norm_sq_stdGaussian
    rw [finrank_euclideanSpace_fin] at h1
    have heq : (fun ω ↦ ‖(Real.sqrt 2)⁻¹ • (u ω + w ω)‖ ^ 2) =
        (fun ω ↦ ‖u ω + w ω‖ ^ 2 / 2) := by
      funext ω
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [heq] at h1
  have hsub_ev : {ω | (nx : ℝ) - Real.sqrt nx ≤ ‖u ω + w ω‖} ⊆
      {ω | ((nx : ℝ) - Real.sqrt nx) ^ 2 / 2 ≤ ‖u ω + w ω‖ ^ 2 / 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hdiff_nn : 0 ≤ (nx : ℝ) - Real.sqrt nx := by
      have hnx2 : (2 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnx
      have hsqrt_le : Real.sqrt nx ≤ (nx : ℝ) := by
        have h1 : Real.sqrt nx ≤ Real.sqrt ((nx : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hnx_pos.le] at h1
      linarith
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hdiff_nn hω 2) (by norm_num)
  have hprob_eq : μ.real {ω | ((nx : ℝ) - Real.sqrt nx) ^ 2 / 2 ≤ ‖u ω + w ω‖ ^ 2 / 2} =
      (TauCeti.Probability.chiSquaredMeasure (nx : ℝ)).real
        (Set.Ici (((nx : ℝ) - Real.sqrt nx) ^ 2 / 2)) := by
    have hpre : {ω | ((nx : ℝ) - Real.sqrt nx) ^ 2 / 2 ≤ ‖u ω + w ω‖ ^ 2 / 2} =
        (fun ω ↦ ‖u ω + w ω‖ ^ 2 / 2) ⁻¹' (Set.Ici (((nx : ℝ) - Real.sqrt nx) ^ 2 / 2)) := rfl
    rw [hpre, ← hlaw_sq.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hlaw_sq.aemeasurable measurableSet_Ici]
  have hmeas_le : μ.real {ω | (nx : ℝ) - Real.sqrt nx ≤ ‖u ω + w ω‖} ≤
      (TauCeti.Probability.chiSquaredMeasure (nx : ℝ)).real
        (Set.Ici (((nx : ℝ) - Real.sqrt nx) ^ 2 / 2)) :=
    (measureReal_mono hsub_ev (measure_ne_top _ _)).trans_eq hprob_eq
  by_cases hle8 : nx ≤ 8
  · have hmem : nx ∈ smallSet := Finset.mem_Icc.mpr ⟨hnx, hle8⟩
    have hc_le : c ≤ cSmall nx := (min_le_right _ _).trans (Finset.inf'_le cSmall hmem)
    set q := (TauCeti.Probability.chiSquaredMeasure (nx : ℝ)).real
      (Set.Ici (((nx : ℝ) - Real.sqrt nx) ^ 2 / 2))
    have hq_exp : q ≤ Real.exp (-(1 - q)) := by
      have h1 := Real.add_one_le_exp (-(1 - q))
      linarith
    have hexp_eq : -(1 - q) = -cSmall nx * (nx : ℝ) := by
      dsimp only [cSmall, q]
      field_simp [hnx_pos.ne']
    refine hmeas_le.trans (hq_exp.trans ?_)
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · push Not at hle8
    have hnx9 : (9 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast (show 9 ≤ nx by omega)
    have hsqrt3 : 3 ≤ Real.sqrt nx := by
      have h1 : Real.sqrt 9 ≤ Real.sqrt nx := Real.sqrt_le_sqrt hnx9
      rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    have hquad_le : (1 + (1 / 2 : ℝ)) * (nx : ℝ) ≤ ((nx : ℝ) - Real.sqrt nx) ^ 2 / 2 := by
      have h1 : 2 * Real.sqrt nx ≤ (nx : ℝ) - Real.sqrt nx := by
        have hsq : Real.sqrt nx * Real.sqrt nx = (nx : ℝ) := Real.mul_self_sqrt hnx_pos.le
        nlinarith
      have h2 : (2 * Real.sqrt nx) ^ 2 ≤ ((nx : ℝ) - Real.sqrt nx) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * Real.sqrt nx) ^ 2 = 4 * (nx : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hnx_pos.le]; ring
      linarith
    have hsub_chi : Set.Ici (((nx : ℝ) - Real.sqrt nx) ^ 2 / 2) ⊆
        {x : ℝ | (1 + (1 / 2 : ℝ)) * (nx : ℝ) ≤ x} :=
      fun x hx ↦ hquad_le.trans hx
    have htail := (measureReal_mono hsub_chi (measure_ne_top _ _)).trans
      (ProbabilityTheory.chiSquaredMeasure_ge_le_exp (k := (nx : ℝ)) (η := 1 / 2)
        hnx_pos.le (by norm_num))
    have hexp_simpl : -(nx : ℝ) * ((1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3) / 2 =
        -(1 / 24 : ℝ) * (nx : ℝ) := by ring
    rw [hexp_simpl] at htail
    have hc_le : c ≤ 1 / 24 := min_le_left _ _
    exact hmeas_le.trans (htail.trans (Real.exp_le_exp.mpr (by nlinarith)))

end GaussianCounterexample

end Papers.arxiv_2608_29908

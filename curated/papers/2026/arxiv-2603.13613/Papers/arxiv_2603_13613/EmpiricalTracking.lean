module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos C. Rodriguez, "Robust Sequential
   Tracking via Bounded Information Geometry and Non-Parametric Field Actions", arXiv:2603.13613
   (v1), https://arxiv.org/abs/2603.13613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13613.GeometricTracker

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Multivariate Gaussian Bridge, 6D LiDAR Kinematics, and Scalar Order-Flow Tracking

Formalization of Sections 3.3, 4.1, and 4.2 (Eqs. 7–8 and empirical tracking laws) of
Carlos C. Rodriguez, *Robust Sequential Tracking via Bounded Information Geometry and
Non-Parametric Field Actions* (`arXiv:2603.13613v1`), proved under standard Lean axioms:

- Section 3.3 multivariate Gaussian bridge to `InformationTheory.deltaDiv`, the full
  $d$-dimensional overlap integral (`gaussianOverlapIntegral_eq_gaussianOverlapCoeff`), the
  one-dimensional `gaussianDeltaOverlap` identification and upper bound `≤ 1`, and the Eq. (8)
  transposed-weight counterexample and repair (`exists_gaussian_transposed_cov_counterexample`).
- Section 4.1 6D white-noise-acceleration kinematics (`kinematicF`, `kinematicG`, `kinematicQ`,
  `positionH`), full four-stage positive-definiteness preservation, $+40\,\mathrm{m}$ LiDAR ghost
  severance (`lidar_ghost_40m_severed`), concrete centroid-drag comparison, and full-cycle 6D
  tracking witnesses (`exists_kinematic_geometricTrackerStep_witness`,
  `exists_kinematic_nondegenerate_witness`).
- Section 4.2 scalar order-flow equivalence (`dropletUpdateMean_fin1_eq_scalarDropletStep`),
  single-step and multi-step transient wick invariance, process-noise variance inflation
  (`tendsto_scalarMahalanobis_predictedVarSeq_zero`), dynamic regime capture
  (`exists_scalarTrackerSeq_regime_capture`), and a concrete ETH-USD witness
  (`eth_orderflow_wick_and_capture_witness`).
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory PaperLib.InformationTheory ProbabilityTheory
  Real Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_13613

/-! ### Section 1: Multivariate Gaussian Bridge and Eq. (8) Counterexample/Repair -/

section MultivariateGaussianBridge

/-- Exact closed-form $\delta$-information separation between nondegenerate multivariate Gaussians
(Section 3.3, Eq. 7): $I_\delta(p : p_0) = (1 - A(\delta)) / (\delta (1 - \delta))$. -/
theorem gaussianDeltaDiv_eq_one_sub_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    deltaDiv δ (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) =
      (1 - gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂) / (δ * (1 - δ)) :=
  deltaDiv_multivariateGaussian_of_posDef hδ μ₁ μ₂ hS₁ hS₂

/-- Exact closed-form multivariate Gaussian $\delta$-overlap integral (Section 3.3, Eq. 8 repair):
for any finite index type `ι`, $\delta \in (0, 1)$, means $\mu_1, \mu_2$, and positive-definite
covariances $S_1, S_2 \succ 0$,
$\int p_{\mu_1, S_1}(x)^\delta p_{\mu_2, S_2}(x)^{1 - \delta} \, dx =
\mathrm{gaussianOverlapCoeff}\,\delta\,\mu_1\,\mu_2\,S_1\,S_2$,
governed by the repaired mixture covariance
`gaussianMixtureCov δ S₁ S₂ = δ • S₂ + (1 - δ) • S₁`. -/
theorem gaussianOverlapIntegral_eq_gaussianOverlapCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∫ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ x ^ δ *
          TauCeti.Probability.multivariateGaussianPDFReal μ₂ S₂ x ^ (1 - δ) =
      gaussianOverlapCoeff δ μ₁ μ₂ S₁ S₂ :=
  integral_multivariateGaussianPDFReal_rpow_mul hδ μ₁ μ₂ hS₁ hS₂

/-- Equal-covariance multivariate Gaussian overlap reduces purely to the exponential Mahalanobis
quadratic form. -/
theorem gaussianOverlapCoeff_same_cov_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianOverlapCoeff δ μ₁ μ₂ S S =
      Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ₁ - μ₂, S⁻¹.toEuclideanLin (μ₁ - μ₂)⟫) :=
  gaussianOverlapCoeff_same_cov δ μ₁ μ₂ hS

/-- Equal-covariance overlap specialization under an explicit equality hypothesis `S = S₀`. -/
theorem gaussianOverlapCoeff_eq_exp_of_cov_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (μ μ₀ : EuclideanSpace ℝ ι) {S S₀ : Matrix ι ι ℝ}
    (hS : S.PosDef) (hcov : S = S₀) :
    gaussianOverlapCoeff δ μ μ₀ S S₀ =
      Real.exp (-(1 / 2) * δ * (1 - δ) * ⟪μ - μ₀, S⁻¹.toEuclideanLin (μ - μ₀)⟫) := by
  subst hcov
  exact gaussianOverlapCoeff_same_cov δ μ μ₀ hS

/-- Closed-form equal-covariance $\delta$-information separation between multivariate Gaussians
with common covariance $S \succ 0$. -/
theorem gaussianDeltaDiv_same_cov_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (μ₁ μ₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    deltaDiv δ (multivariateGaussian μ₁ S) (multivariateGaussian μ₂ S) =
      (1 - Real.exp (-(1 / 2) * δ * (1 - δ) *
        ⟪μ₁ - μ₂, S⁻¹.toEuclideanLin (μ₁ - μ₂)⟫)) / (δ * (1 - δ)) :=
  deltaDiv_multivariateGaussian_same_cov hδ μ₁ μ₂ hS

private lemma posDef_fin_one_matrix {v : ℝ} (hv : 0 < v) :
    (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have hsymm : (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  have hquad : star x ⬝ᵥ (Matrix.of ![![v]] *ᵥ x) = v * x 0 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  exact mul_pos hv (sq_pos_of_ne_zero hx0)

/-- The repaired one-dimensional overlap formula `gaussianDeltaOverlap δ v v₀` equals the
centered $1\times 1$ specialization of `gaussianOverlapCoeff`. -/
theorem gaussianDeltaOverlap_eq_gaussianOverlapCoeff (δ : ℝ) {v v₀ : ℝ}
    (_hv : 0 < v) (_hv₀ : 0 < v₀) :
    gaussianDeltaOverlap δ v v₀ =
      gaussianOverlapCoeff δ (0 : EuclideanSpace ℝ (Fin 1)) 0
        (Matrix.of ![![v]]) (Matrix.of ![![v₀]]) := by
  have hdet1 : (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ).det = v := by
    simp [Matrix.det_unique]
  have hdet2 : (Matrix.of ![![v₀]] : Matrix (Fin 1) (Fin 1) ℝ).det = v₀ := by
    simp [Matrix.det_unique]
  have hdet_mix :
      (gaussianMixtureCov δ (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.of ![![v₀]])).det = δ * v₀ + (1 - δ) * v := by
    rw [gaussianMixtureCov_def, Matrix.det_unique]
    simp
  rw [gaussianDeltaOverlap_def, gaussianOverlapCoeff_same_mean, hdet1, hdet2, hdet_mix]

/-- Upper bound `gaussianDeltaOverlap δ v v₀ ≤ 1` for $\delta \in (0, 1)$ and $v, v_0 > 0$. -/
theorem gaussianDeltaOverlap_le_one {δ v v₀ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hv : 0 < v) (hv₀ : 0 < v₀) :
    gaussianDeltaOverlap δ v v₀ ≤ 1 := by
  rw [gaussianDeltaOverlap_eq_gaussianOverlapCoeff δ hv hv₀]
  exact gaussianOverlapCoeff_le_one hδ 0 0 (posDef_fin_one_matrix hv)
    (posDef_fin_one_matrix hv₀)

/-- **Disproof and repair of Eq. (8) transposed mixture weights**: for $d = 1$, $\delta = 9/10$,
$v = 1$, $v_0 = 100$, the paper's transposed mixture variance $v_{\mathrm{paper}} =
(1 - \delta) v_0 + \delta v = 109 / 10$ gives overlap $a_{\mathrm{paper}} > 1$ and negative
separation $(1 - a_{\mathrm{paper}}) / (\delta (1 - \delta)) < 0$, whereas the repaired mixture
variance $v_{\mathrm{true}} = \delta v_0 + (1 - \delta) v = 901 / 10$ gives
$0 < a_{\mathrm{true}} < 1$ and strictly positive $\delta$-information separation agreeing with
`deltaDiv`. -/
theorem exists_gaussian_transposed_cov_counterexample :
    ∃ δ v v₀ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < v ∧ 0 < v₀ ∧
      let v_paper := (1 - δ) * v₀ + δ * v
      let a_paper := v ^ ((1 - δ) / 2) * v₀ ^ (δ / 2) / Real.sqrt v_paper
      let v_true := δ * v₀ + (1 - δ) * v
      let a_true := gaussianDeltaOverlap δ v v₀
      0 < v_paper ∧ 0 < v_true ∧
        1 < a_paper ∧ (1 - a_paper) / (δ * (1 - δ)) < 0 ∧
        0 < a_true ∧ a_true < 1 ∧ 0 < (1 - a_true) / (δ * (1 - δ)) ∧
        deltaDiv δ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of ![![v]]))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of ![![v₀]])) =
          (1 - a_true) / (δ * (1 - δ)) := by
  refine ⟨9 / 10, 1, 100, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  have hv_paper_eq : (1 - (9 / 10 : ℝ)) * 100 + (9 / 10 : ℝ) * 1 = 109 / 10 := by norm_num
  have hv_true_eq : (9 / 10 : ℝ) * 100 + (1 - (9 / 10 : ℝ)) * 1 = 901 / 10 := by norm_num
  have hv_paper_pos : (0 : ℝ) < (1 - 9 / 10) * 100 + 9 / 10 * 1 := by norm_num
  have hv_true_pos : (0 : ℝ) < 9 / 10 * 100 + (1 - 9 / 10) * 1 := by norm_num
  have hden_pos : (0 : ℝ) < (9 / 10 : ℝ) * (1 - 9 / 10) := by norm_num
  have hnum_eq : (1 : ℝ) ^ ((1 - (9 / 10 : ℝ)) / 2) * (100 : ℝ) ^ ((9 / 10 : ℝ) / 2) =
      (100 : ℝ) ^ (9 / 20 : ℝ) := by
    rw [Real.one_rpow, one_mul]
    norm_num
  have hpow20 : ((100 : ℝ) ^ (9 / 20 : ℝ)) ^ (20 : ℕ) = (100 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
    norm_num
  have hsqrt_paper_20 : (Real.sqrt (109 / 10 : ℝ)) ^ (20 : ℕ) = (109 / 10 : ℝ) ^ (10 : ℕ) := by
    calc (Real.sqrt (109 / 10 : ℝ)) ^ (20 : ℕ)
        = ((Real.sqrt (109 / 10 : ℝ)) ^ 2) ^ (10 : ℕ) := by ring
      _ = (109 / 10 : ℝ) ^ (10 : ℕ) := by rw [Real.sq_sqrt (by norm_num)]
  have hsqrt_true_20 : (Real.sqrt (901 / 10 : ℝ)) ^ (20 : ℕ) = (901 / 10 : ℝ) ^ (10 : ℕ) := by
    calc (Real.sqrt (901 / 10 : ℝ)) ^ (20 : ℕ)
        = ((Real.sqrt (901 / 10 : ℝ)) ^ 2) ^ (10 : ℕ) := by ring
      _ = (901 / 10 : ℝ) ^ (10 : ℕ) := by rw [Real.sq_sqrt (by norm_num)]
  have hlt_paper : Real.sqrt (109 / 10 : ℝ) < (100 : ℝ) ^ (9 / 20 : ℝ) := by
    rw [← pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : 20 ≠ 0), hsqrt_paper_20, hpow20]
    norm_num
  have hlt_true : (100 : ℝ) ^ (9 / 20 : ℝ) < Real.sqrt (901 / 10 : ℝ) := by
    rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.sqrt_nonneg _) (by norm_num : 20 ≠ 0), hpow20, hsqrt_true_20]
    norm_num
  have ha_paper_gt :
      1 < (1 : ℝ) ^ ((1 - (9 / 10 : ℝ)) / 2) * (100 : ℝ) ^ ((9 / 10 : ℝ) / 2) /
        Real.sqrt ((1 - (9 / 10 : ℝ)) * 100 + (9 / 10 : ℝ) * 1) := by
    rw [hv_paper_eq, hnum_eq, one_lt_div (Real.sqrt_pos.2 (by norm_num))]
    exact hlt_paper
  have ha_true_pos : 0 < gaussianDeltaOverlap (9 / 10) 1 100 := by
    rw [gaussianDeltaOverlap_def]
    positivity
  have ha_true_lt : gaussianDeltaOverlap (9 / 10) 1 100 < 1 := by
    rw [gaussianDeltaOverlap_def, hv_true_eq, hnum_eq, div_lt_one (Real.sqrt_pos.2 (by norm_num))]
    exact hlt_true
  have hdiv :
      deltaDiv (9 / 10) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of ![![1]]))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of ![![100]])) =
        (1 - gaussianDeltaOverlap (9 / 10) 1 100) / ((9 / 10 : ℝ) * (1 - 9 / 10)) := by
    rw [gaussianDeltaDiv_eq_one_sub_overlap ⟨by norm_num, by norm_num⟩ 0 0
      (posDef_fin_one_matrix (by norm_num)) (posDef_fin_one_matrix (by norm_num)),
      ← gaussianDeltaOverlap_eq_gaussianOverlapCoeff (9 / 10) (by norm_num) (by norm_num)]
  refine ⟨hv_paper_pos, hv_true_pos, ha_paper_gt, ?_, ha_true_pos, ha_true_lt, ?_, hdiv⟩
  · exact div_neg_of_neg_of_pos (sub_neg.2 ha_paper_gt) hden_pos
  · exact div_pos (sub_pos.2 ha_true_lt) hden_pos

end MultivariateGaussianBridge

/-! ### Section 2: 6D LiDAR Kinematics and $+40\,\mathrm{m}$ Ghost Severance -/

section LidarKinematics

private lemma kinematicG_mul_transpose_entry (dt : ℝ) (i j : Fin 6) :
    (kinematicG dt * (kinematicG dt)ᵀ) i j =
      if i.val < 3 ∧ j.val = i.val then dt ^ 4 / 4
      else if i.val < 3 ∧ j.val = i.val + 3 then dt ^ 3 / 2
      else if 3 ≤ i.val ∧ j.val + 3 = i.val then dt ^ 3 / 2
      else if 3 ≤ i.val ∧ j.val = i.val then dt ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  rcases Nat.lt_or_ge i.val 3 with hi | hi
  · let k₀ : Fin 3 := ⟨i.val, hi⟩
    have hk₀ : k₀.val = i.val := rfl
    have hsum :
        ∑ k : Fin 3, kinematicG dt i k * (kinematicG dt)ᵀ k j =
          kinematicG dt i k₀ * (kinematicG dt)ᵀ k₀ j := by
      refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)
      have hval : k.val ≠ i.val := fun h ↦ hk (Fin.ext h)
      have hG : kinematicG dt i k = 0 := by
        rw [kinematicG_apply, ite_eq_right (fun h ↦ absurd h.symm hval),
          ite_eq_right (fun h ↦ by omega)]
      rw [hG, zero_mul]
    have hGi : kinematicG dt i k₀ = dt ^ 2 / 2 := by
      rw [kinematicG_apply, ite_eq_left hk₀.symm]
    rw [hsum, hGi]
    by_cases hj1 : j.val = i.val
    · have hGj : (kinematicG dt)ᵀ k₀ j = dt ^ 2 / 2 := by
        rw [Matrix.transpose_apply, kinematicG_apply, ite_eq_left (hj1.trans hk₀.symm)]
      rw [hGj, ite_eq_left ⟨hi, hj1⟩]
      ring
    · by_cases hj2 : j.val = i.val + 3
      · have hGj : (kinematicG dt)ᵀ k₀ j = dt := by
          rw [Matrix.transpose_apply, kinematicG_apply,
            ite_eq_right (fun h ↦ absurd (h.trans hk₀) hj1),
            ite_eq_left (hj2.trans (congrArg (· + 3) hk₀.symm))]
        rw [hGj, ite_eq_right (fun h ↦ absurd h.2 hj1),
          ite_eq_left ⟨hi, hj2⟩]
        ring
      · have hGj : (kinematicG dt)ᵀ k₀ j = 0 := by
          rw [Matrix.transpose_apply, kinematicG_apply,
            ite_eq_right (fun h ↦ absurd (h.trans hk₀) hj1),
            ite_eq_right (fun h ↦ absurd (h.trans (congrArg (· + 3) hk₀)) hj2)]
        rw [hGj, ite_eq_right (fun h ↦ absurd h.2 hj1), ite_eq_right (fun h ↦ absurd h.2 hj2),
          ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ absurd h.2 hj1)]
        ring
  · let k₀ : Fin 3 := ⟨i.val - 3, by omega⟩
    have hk₀ : k₀.val = i.val - 3 := rfl
    have hsum :
        ∑ k : Fin 3, kinematicG dt i k * (kinematicG dt)ᵀ k j =
          kinematicG dt i k₀ * (kinematicG dt)ᵀ k₀ j := by
      refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)
      have hval : k.val ≠ i.val - 3 := fun h ↦ hk (Fin.ext h)
      have hG : kinematicG dt i k = 0 := by
        rw [kinematicG_apply, ite_eq_right (fun h ↦ by omega),
          ite_eq_right (fun h ↦ by omega)]
      rw [hG, zero_mul]
    have hGi : kinematicG dt i k₀ = dt := by
      rw [kinematicG_apply, ite_eq_right (fun h ↦ by omega),
        ite_eq_left (by omega)]
    rw [hsum, hGi]
    by_cases hj1 : j.val + 3 = i.val
    · have hGj : (kinematicG dt)ᵀ k₀ j = dt ^ 2 / 2 := by
        rw [Matrix.transpose_apply, kinematicG_apply, ite_eq_left (by omega)]
      rw [hGj, ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
        ite_eq_left ⟨hi, hj1⟩]
      ring
    · by_cases hj2 : j.val = i.val
      · have hGj : (kinematicG dt)ᵀ k₀ j = dt := by
          rw [Matrix.transpose_apply, kinematicG_apply, ite_eq_right (fun h ↦ by omega),
            ite_eq_left (by omega)]
        rw [hGj, ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
          ite_eq_right (fun h ↦ absurd h.2 hj1), ite_eq_left ⟨hi, hj2⟩]
        ring
      · have hGj : (kinematicG dt)ᵀ k₀ j = 0 := by
          rw [Matrix.transpose_apply, kinematicG_apply, ite_eq_right (fun h ↦ by omega),
            ite_eq_right (fun h ↦ by omega)]
        rw [hGj, ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
          ite_eq_right (fun h ↦ absurd h.2 hj1), ite_eq_right (fun h ↦ absurd h.2 hj2)]
        ring

/-- Rank-3 discrete white-noise-acceleration covariance factorization
`kinematicQ dt σa = (σa ^ 2) • (kinematicG dt * (kinematicG dt)ᵀ)`. -/
theorem kinematicQ_eq_smul_mul_transpose (dt σa : ℝ) :
    kinematicQ dt σa = (σa ^ 2) • (kinematicG dt * (kinematicG dt)ᵀ) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, kinematicQ_apply, kinematicG_mul_transpose_entry]
  split_ifs <;> ring

/-- The 6D constant-velocity transition matrix `kinematicF dt` has determinant `1`. -/
theorem det_kinematicF (dt : ℝ) : (kinematicF dt).det = 1 := by
  have htri : (kinematicF dt).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    rw [kinematicF_apply]
    split_ifs with h1 h2
    · exfalso; exact ne_of_gt hij' h1
    · exfalso; omega
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simp [kinematicF_apply]

/-- Invertibility of the 6D kinematic transition matrix `kinematicF dt`. -/
theorem isUnit_kinematicF (dt : ℝ) : IsUnit (kinematicF dt) :=
  (Matrix.isUnit_iff_isUnit_det (kinematicF dt)).mpr (by rw [det_kinematicF]; exact isUnit_one)

/-- Positive semidefiniteness of the 6D process-noise covariance `kinematicQ dt σa`. -/
theorem posSemidef_kinematicQ (dt σa : ℝ) : (kinematicQ dt σa).PosSemidef := by
  rw [kinematicQ_eq_smul_mul_transpose]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hG : (kinematicG dt * (kinematicG dt)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h1.mul_mul_conjTranspose_same (kinematicG dt)
  exact hG.smul (sq_nonneg σa)

private lemma positionH_mul_transpose :
    positionH * positionHᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six]

/-- Spatial projection `positionH * S₀ * positionHᵀ` preserves strict positive definiteness. -/
theorem posDef_positionH_mul_cov {S₀ : Matrix (Fin 6) (Fin 6) ℝ} (hS₀ : S₀.PosDef) :
    (positionH * S₀ * positionHᵀ).PosDef := by
  have hsymm : (positionH * S₀ * positionHᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hS₀.posSemidef.mul_mul_conjTranspose_same positionH).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hHTv : positionHᵀ *ᵥ v ≠ 0 := fun hzero ↦ hv <| by
    have hmul : (positionH * positionHᵀ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    rwa [positionH_mul_transpose, Matrix.one_mulVec] at hmul
  have hquad : star v ⬝ᵥ ((positionH * S₀ * positionHᵀ) *ᵥ v) =
      star (positionHᵀ *ᵥ v) ⬝ᵥ (S₀ *ᵥ (positionHᵀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp
  rw [hquad]
  exact hS₀.dotProduct_mulVec_pos hHTv

/-- Projection of the 6D identity covariance matrix equals the 3D identity matrix. -/
theorem positionH_mul_one_mul_transpose :
    positionH * (1 : Matrix (Fin 6) (Fin 6) ℝ) * positionHᵀ = 1 := by
  rw [Matrix.mul_one, positionH_mul_transpose]

/-- Full four-stage positive-definiteness preservation for the 6D kinematic tracker:
predicted 6D covariance, projected 3D spatial prior, single-step and iterated Phase-2 droplet
covariances, and Phase-3 posterior 6D covariance all remain strictly positive definite. -/
theorem posDef_kinematic_full_step {n : ℕ} (δ ν α dt σa : ℝ)
    {Rmin : Matrix (Fin 3) (Fin 3) ℝ} {Sprev : Matrix (Fin 6) (Fin 6) ℝ}
    (hSprev : Sprev.PosDef) (hRmin : Rmin.PosDef) (k : ℕ)
    (μprev : EuclideanSpace ℝ (Fin 6)) (Y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    let μ₀ := phase1PredMean (kinematicF dt) μprev
    let S₀ := phase1PredCov (kinematicF dt) (kinematicQ dt σa) Sprev
    let Sspatial := positionH * S₀ * positionHᵀ
    let sp := phase2Iterate δ ν α Rmin Y k (positionH.toEuclideanLin μ₀, Sspatial)
    S₀.PosDef ∧ Sspatial.PosDef ∧
      (dropletUpdateCov δ ν α Sspatial Rmin (positionH.toEuclideanLin μ₀) Y).PosDef ∧
      sp.2.PosDef ∧
      (phase3UpdateCov positionH S₀ sp.2).PosDef := by
  intro μ₀ S₀ Sspatial sp
  have hS₀ : S₀.PosDef :=
    posDef_phase1PredCov_of_isUnit (isUnit_kinematicF dt) hSprev (posSemidef_kinematicQ dt σa)
  have hSspatial : Sspatial.PosDef := posDef_positionH_mul_cov hS₀
  have hdrop : (dropletUpdateCov δ ν α Sspatial Rmin (positionH.toEuclideanLin μ₀) Y).PosDef :=
    posDef_dropletUpdateCov δ ν α hSspatial hRmin _ Y
  have hsp : sp.2.PosDef := posDef_phase2Iterate δ ν α hSspatial hRmin _ Y k
  have hS3 : (phase3UpdateCov positionH S₀ sp.2).PosDef := posDef_phase3UpdateCov positionH hS₀ hsp
  exact ⟨hS₀, hSspatial, hdrop, hsp, hS3⟩

private lemma mahalanobisSq_ghost_40m :
    ProbabilityTheory.mahalanobisSq 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (WithLp.toLp 2 ![0, 40, 0]) = 1600 := by
  rw [ProbabilityTheory.mahalanobisSq_one, sub_zero, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  simp [Fin.sum_univ_three]
  norm_num

/-- **Analytical severance of $+40\,\mathrm{m}$ LiDAR reflection ghosts**: relative to the
unit spatial prior `(0, 1)`, the offset `(0, 40, 0)` has squared Mahalanobis distance `1600`,
receives exact zero droplet weight, and leaves both `dropletTotalWeight` and `dropletUpdateMean`
invariant under any appended ghost cluster at `(0, 40, 0)`. -/
theorem lidar_ghost_40m_severed {n : ℕ} {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < dropletThreshold δ ν α) (hcut : mahalanobisCutoffSq δ ν α < 1600)
    (Yvalid : Fin n → EuclideanSpace ℝ (Fin 3)) :
    let yghost : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 40, 0]
    ProbabilityTheory.mahalanobisSq 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) yghost = 1600 ∧
      dropletPointWeight δ ν α (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 yghost = 0 ∧
      (∀ (m : ℕ) (Yghost : Fin m → EuclideanSpace ℝ (Fin 3)),
        (∀ j, Yghost j = yghost) →
        dropletTotalWeight δ ν α (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (Fin.append Yvalid Yghost) =
          dropletTotalWeight δ ν α (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Yvalid ∧
        dropletUpdateMean δ ν α (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (Fin.append Yvalid Yghost) =
          dropletUpdateMean δ ν α (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Yvalid) := by
  intro yghost
  have hmah : ProbabilityTheory.mahalanobisSq 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) yghost = 1600 :=
    mahalanobisSq_ghost_40m
  have hgt : mahalanobisCutoffSq δ ν α <
      ProbabilityTheory.mahalanobisSq 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) yghost := by
    rw [hmah]; exact hcut
  refine ⟨hmah, (dropletPointWeight_eq_zero_iff hδ ht 1 0 yghost).2 hgt, fun m Yghost hY ↦ ?_⟩
  have hghost : ∀ j : Fin m, mahalanobisCutoffSq δ ν α <
      ProbabilityTheory.mahalanobisSq 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) (Yghost j) :=
    fun j ↦ by rw [hY j]; exact hgt
  exact ⟨dropletTotalWeight_append_ghosts hδ ht 1 0 Yvalid Yghost hghost,
    dropletUpdateMean_append_ghosts hδ ht 1 0 Yvalid Yghost hghost⟩

private lemma mahalanobisCutoffSq_half_half_one_bounds :
    5.5 < mahalanobisCutoffSq (1 / 2) (1 / 2) 1 ∧
      mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < 6 := by
  have ht : dropletThreshold (1 / 2) (1 / 2) 1 = 1 / 2 := by
    rw [dropletThreshold_def]; norm_num
  have hcut : mahalanobisCutoffSq (1 / 2) (1 / 2) 1 = 8 * Real.log 2 := by
    rw [mahalanobisCutoffSq_def, ht, one_div, Real.log_inv]
    ring
  rw [hcut]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Concrete $+40\,\mathrm{m}$ LiDAR comparison: with one valid return at `0` and one reflection
ghost at `(0, 40, 0)`, `dropletUpdateMean` stays at `0`, whereas `unconstrainedSampleMean` is
dragged halfway to `![0, 20, 0]`. -/
theorem lidar_ghost_40m_concrete_witness :
    let Yvalid : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let Yghost : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 40, 0]
    let Y := Fin.append Yvalid Yghost
    dropletUpdateMean (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Y = 0 ∧
      unconstrainedSampleMean Y = WithLp.toLp 2 ![0, 20, 0] ∧
      dropletUpdateMean (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Y ≠
        unconstrainedSampleMean Y := by
  intro Yvalid Yghost Y
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : 0 < dropletThreshold (1 / 2) (1 / 2) 1 := by
    rw [dropletThreshold_def]; norm_num
  have ht₁ : dropletThreshold (1 / 2) (1 / 2) 1 < 1 :=
    dropletThreshold_lt_one hδ (by norm_num) (by norm_num)
  have hcut : mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < 1600 :=
    lt_trans mahalanobisCutoffSq_half_half_one_bounds.2 (by norm_num)
  have hsev := (lidar_ghost_40m_severed hδ ht hcut Yvalid).2.2 1 Yghost (fun _ ↦ rfl)
  have hw0 : dropletPointWeight (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by
    rw [dropletPointWeight_def, pointOverlap_self,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 ht₁.le))]
  have hW : dropletTotalWeight (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Yvalid = 1 := by
    rw [dropletTotalWeight_def, Fin.sum_univ_one]
    exact hw0
  have hdrop_valid :
      dropletUpdateMean (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Yvalid = 0 := by
    rw [dropletUpdateMean_def, ite_eq_right (by rw [hW]; exact one_ne_zero), hW]
    simp [Yvalid]
  have hdrop : dropletUpdateMean (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Y = 0 := by
    rw [hsev.2, hdrop_valid]
  have hmean : unconstrainedSampleMean Y = WithLp.toLp 2 ![0, 20, 0] := by
    rw [unconstrainedSampleMean_def, Fin.sum_univ_add]
    simp only [Y, Fin.append_left, Fin.append_right, Fin.sum_univ_one, Yvalid, Yghost,
      Nat.cast_add, Nat.cast_one]
    ext i
    fin_cases i <;> simp
    norm_num
  have hne : dropletUpdateMean (1 / 2) (1 / 2) 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 Y ≠
      unconstrainedSampleMean Y := by
    rw [hdrop, hmean]
    intro heq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) heq
    simp at h1
  exact ⟨hdrop, hmean, hne⟩

private lemma positionH_phase1PredCov_one (dt σa : ℝ) :
    positionH * phase1PredCov (kinematicF dt) (kinematicQ dt σa) 1 * positionHᵀ =
      (1 + dt ^ 2 + σa ^ 2 * (dt ^ 4 / 4)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [phase1PredCov_eq, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six] <;> ring

/-- **Non-degenerate 6D full-cycle kinematic tracking witness**: across prediction, two Phase-2
droplet iterations, and Kalman measurement update, appending a $+40\,\mathrm{m}$ reflection ghost
to a valid return leaves the full 6D output state and covariance identical while preserving strict
positive definiteness. -/
theorem exists_kinematic_geometricTrackerStep_witness :
    ∃ (δ ν α dt σa : ℝ) (k : ℕ) (Rmin : Matrix (Fin 3) (Fin 3) ℝ)
      (μprev : EuclideanSpace ℝ (Fin 6)) (Sprev : Matrix (Fin 6) (Fin 6) ℝ)
      (Yvalid Yghost : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < dropletThreshold δ ν α ∧
      Sprev.PosDef ∧ Rmin.PosDef ∧
      geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
        μprev Sprev (Fin.append Yvalid Yghost) =
        geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
          μprev Sprev Yvalid ∧
      (geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
        μprev Sprev (Fin.append Yvalid Yghost)).2.PosDef := by
  let Yvalid : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let Yghost : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 40, 0]
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : 0 < dropletThreshold (1 / 2) (1 / 2) 1 := by
    rw [dropletThreshold_def]; norm_num
  have ht₁ : dropletThreshold (1 / 2) (1 / 2) 1 ≤ 1 :=
    (dropletThreshold_lt_one hδ (by norm_num) (by norm_num)).le
  have hcut : mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < 6 :=
    mahalanobisCutoffSq_half_half_one_bounds.2
  refine ⟨1 / 2, 1 / 2, 1, 1, 1, 2, 1, 0, 1, Yvalid, Yghost,
    hδ, ht, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_⟩
  · refine geometricTrackerStep_append_ghosts hδ ht (kinematicF 1) (kinematicQ 1 1)
      positionH 1 2 0 1 Yvalid Yghost fun s hs j ↦ ?_
    dsimp only
    have hμ₀ : phase1PredMean (kinematicF 1) 0 = 0 := by
      rw [phase1PredMean_def, map_zero]
    have hS₀ : positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 1) 1 * positionHᵀ =
        (9 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [positionH_phase1PredCov_one]; norm_num
    have hstep1 : phase2Step (1 / 2) (1 / 2) 1 1 Yvalid
        (0, (9 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (0, 1) := by
      exact (phase2Step_singleton_fixedPoint (1 / 2) (1 / 2) 1 1
        ((9 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (by rw [pointOverlap_self]; exact ht₁) ht₁).1
    have hj : Yghost j = WithLp.toLp 2 ![0, 40, 0] := rfl
    rcases Nat.lt_succ_iff.1 hs with hs1
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hs0
    · have hst1 : phase2Iterate (1 / 2) (1 / 2) 1 1 Yvalid 1
          (positionH.toEuclideanLin (phase1PredMean (kinematicF 1) 0),
            positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 1) 1 * positionHᵀ) =
          (0, 1) := by
        rw [hμ₀, map_zero, hS₀, phase2Iterate_def, Function.iterate_one, hstep1]
      rw [hst1, hj, mahalanobisSq_ghost_40m]
      linarith [hcut]
    · have hs_zero : s = 0 := Nat.lt_one_iff.1 hs0
      subst hs_zero
      have hst0 : phase2Iterate (1 / 2) (1 / 2) 1 1 Yvalid 0
          (positionH.toEuclideanLin (phase1PredMean (kinematicF 1) 0),
            positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 1) 1 * positionHᵀ) =
          (0, (9 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [hμ₀, map_zero, hS₀, phase2Iterate_def, Function.iterate_zero, id_eq]
      rw [hst0, hj, ProbabilityTheory.mahalanobisSq_smul_left (by norm_num),
        mahalanobisSq_ghost_40m]
      linarith [hcut]
  · rw [geometricTrackerStep_def]
    exact (posDef_kinematic_full_step (1 / 2) (1 / 2) 1 1 1
      Matrix.PosDef.one Matrix.PosDef.one 2 0 (Fin.append Yvalid Yghost)).2.2.2.2

private lemma mahalanobisSq_diagonal {d : Fin 3 → ℝ} (hd : ∀ i, d i ≠ 0)
    (μ y : EuclideanSpace ℝ (Fin 3)) :
    ProbabilityTheory.mahalanobisSq μ (Matrix.diagonal d) y =
      ∑ i : Fin 3, (y i - μ i) ^ 2 / d i := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  rw [ProbabilityTheory.mahalanobisSq_def, hinv]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma positionH_mul_cov_entry (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 3) :
    (positionH * M * positionHᵀ) i j = M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
  let i₆ : Fin 6 := ⟨i.val, by omega⟩
  have hi₆ : i.val = i₆.val := rfl
  let j₆ : Fin 6 := ⟨j.val, by omega⟩
  have hj₆ : j.val = j₆.val := rfl
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i₆]
  · rw [positionH_apply, ite_eq_left hi₆, one_mul, Matrix.mul_apply, Finset.sum_eq_single j₆]
    · rw [Matrix.transpose_apply, positionH_apply, ite_eq_left hj₆, mul_one]
    · intro l _ hl
      have hne : j.val ≠ l.val := fun h ↦ hl (Fin.ext (h.symm.trans hj₆))
      rw [Matrix.transpose_apply, positionH_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j₆) h
  · intro k _ hk
    have hne : i.val ≠ k.val := fun h ↦ hk (Fin.ext (h.symm.trans hi₆))
    rw [positionH_apply, ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i₆) h

private lemma kinematicF_mul_diagonal_apply (dt : ℝ) (d : Fin 6 → ℝ) (i k : Fin 6) :
    (kinematicF dt * Matrix.diagonal d) i k =
      if i = k then d k else if i.val + 3 = k.val then dt * d k else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq, kinematicF_apply]
    by_cases h1 : i = k
    · rw [ite_eq_left h1, ite_eq_left h1, one_mul]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i.val + 3 = k.val
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, zero_mul]
  · intro l _ hl
    rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Non-degenerate multi-point 6D full-cycle kinematic tracking witness**: with `n = 2` distinct
valid returns, `m = 2` reflection ghosts at `+40` m offset in `y`, nonzero initial 6D state
`μprev = ![1, 2, 0, 1, 1, 0]`, and non-identity positive-definite covariances `Sprev ≠ 1` and
`Rmin ≠ 1`, `geometricTrackerStep` across `k = 2` Phase-2 droplet iterations is invariant to the
ghost cluster while preserving strict positive definiteness of the posterior 6D covariance. -/
theorem exists_kinematic_nondegenerate_witness :
    ∃ (δ ν α dt σa : ℝ) (k : ℕ) (Rmin : Matrix (Fin 3) (Fin 3) ℝ)
      (μprev : EuclideanSpace ℝ (Fin 6)) (Sprev : Matrix (Fin 6) (Fin 6) ℝ)
      (Yvalid Yghost : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < dropletThreshold δ ν α ∧ 0 < k ∧
      μprev ≠ 0 ∧ Sprev.PosDef ∧ Sprev ≠ 1 ∧ Rmin.PosDef ∧ Rmin ≠ 1 ∧
      Yvalid 0 ≠ Yvalid 1 ∧
      (∀ j : Fin 2, Yghost j = Yvalid j + WithLp.toLp 2 ![0, 40, 0]) ∧
      geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
        μprev Sprev (Fin.append Yvalid Yghost) =
        geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
          μprev Sprev Yvalid ∧
      (geometricTrackerStep δ ν α (kinematicF dt) (kinematicQ dt σa) positionH Rmin k
        μprev Sprev (Fin.append Yvalid Yghost)).2.PosDef := by
  let μprev : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 2, 0, 1, 1, 0]
  let Sprev : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![2, 3, 1, 1, 2, 1]
  let Rmin : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 1]
  let Yvalid : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 3, 0], WithLp.toLp 2 ![3, 3, 0]]
  let Yghost : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ Yvalid j + WithLp.toLp 2 ![0, 40, 0]
  let μs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 3, 0]
  let Ss : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 6, 3]
  let S₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 3, 1]
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : 0 < dropletThreshold (1 / 2) (1 / 2) 1 := by
    rw [dropletThreshold_def]; norm_num
  have hμprev_ne : μprev ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) h
    simp [μprev] at h0
  have hSprev : Sprev.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSprev_ne : Sprev ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M 0 0) h
    simp [Sprev] at h00
  have hRmin : Rmin.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hRmin_ne : Rmin ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [Rmin] at h00
  have hY_ne : Yvalid 0 ≠ Yvalid 1 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    simp [Yvalid] at h0
  have hμ₀ : positionH.toEuclideanLin (phase1PredMean (kinematicF 1) μprev) = μs := by
    ext i
    rw [phase1PredMean_def]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    fin_cases i <;> simp [Fin.sum_univ_six, μprev, μs] <;> norm_num
  have hS₀ : positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 2) Sprev * positionHᵀ = Ss := by
    rw [phase1PredCov_eq]
    ext i j
    rw [positionH_mul_cov_entry, Matrix.add_apply, Matrix.mul_apply]
    simp only [kinematicF_mul_diagonal_apply, Matrix.transpose_apply, kinematicF_apply,
      kinematicQ_apply, Sprev]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_six, Ss] <;> norm_num
  have hSs_ne : ∀ i : Fin 3, (![4, 6, 3] : Fin 3 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  have hS₁_ne : ∀ i : Fin 3, (![3, 3, 1] : Fin 3 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  have hmah0 : ProbabilityTheory.mahalanobisSq μs Ss (Yvalid 0) = 1 / 4 := by
    rw [mahalanobisSq_diagonal hSs_ne, Fin.sum_univ_three]
    simp [μs, Yvalid]
    norm_num
  have hmah1 : ProbabilityTheory.mahalanobisSq μs Ss (Yvalid 1) = 1 / 4 := by
    rw [mahalanobisSq_diagonal hSs_ne, Fin.sum_univ_three]
    simp [μs, Yvalid]
    norm_num
  let w : ℝ := Real.exp (-1 / 32)
  have hw_pos : 0 < w := Real.exp_pos _
  have hov0 : pointOverlap (1 / 2) Ss μs (Yvalid 0) = w := by
    rw [pointOverlap_def, hmah0]
    norm_num [w]
  have hov1 : pointOverlap (1 / 2) Ss μs (Yvalid 1) = w := by
    rw [pointOverlap_def, hmah1]
    norm_num [w]
  have hle : dropletThreshold (1 / 2) (1 / 2) 1 ≤ w := by
    rw [dropletThreshold_def]
    have hexp := Real.add_one_le_exp (-1 / 32 : ℝ)
    dsimp only [w]
    linarith
  have hw0 : dropletPointWeight (1 / 2) (1 / 2) 1 Ss μs (Yvalid 0) = w := by
    rw [dropletPointWeight_def, hov0, ite_eq_right (not_lt.2 hle)]
  have hw1 : dropletPointWeight (1 / 2) (1 / 2) 1 Ss μs (Yvalid 1) = w := by
    rw [dropletPointWeight_def, hov1, ite_eq_right (not_lt.2 hle)]
  have hW : dropletTotalWeight (1 / 2) (1 / 2) 1 Ss μs Yvalid = 2 * w := by
    rw [dropletTotalWeight_def, Fin.sum_univ_two, hw0, hw1]
    ring
  have hW_ne : dropletTotalWeight (1 / 2) (1 / 2) 1 Ss μs Yvalid ≠ 0 := by
    rw [hW]
    positivity
  have hmean1 : dropletUpdateMean (1 / 2) (1 / 2) 1 Ss μs Yvalid = μs := by
    rw [dropletUpdateMean_def, ite_eq_right hW_ne, hW, Fin.sum_univ_two, hw0, hw1]
    ext i
    fin_cases i
    · simp [Yvalid, μs]; field_simp [hw_pos.ne']; norm_num
    · simp [Yvalid, μs]; field_simp [hw_pos.ne']; norm_num
    · simp [Yvalid, μs]
  have hdiff0 : Yvalid 0 - μs = WithLp.toLp 2 ![-1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Yvalid, μs]
    norm_num
  have hdiff1 : Yvalid 1 - μs = WithLp.toLp 2 ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Yvalid, μs]
    norm_num
  have hcov1 : dropletUpdateCov (1 / 2) (1 / 2) 1 Ss Rmin μs Yvalid = S₁ := by
    rw [dropletUpdateCov_def, ite_eq_right hW_ne]
    dsimp only
    rw [hmean1, hW, Fin.sum_univ_two, hw0, hw1, hdiff0, hdiff1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmin, S₁]
    field_simp [hw_pos.ne']
    norm_num
  have hstep1 : phase2Step (1 / 2) (1 / 2) 1 Rmin Yvalid (μs, Ss) = (μs, S₁) := by
    rw [phase2Step_def, hmean1, hcov1]
  have hcut : mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < 6 :=
    mahalanobisCutoffSq_half_half_one_bounds.2
  refine ⟨1 / 2, 1 / 2, 1, 1, 2, 2, Rmin, μprev, Sprev, Yvalid, Yghost, hδ, ht, by norm_num,
    hμprev_ne, hSprev, hSprev_ne, hRmin, hRmin_ne, hY_ne, fun _ ↦ rfl, ?_, ?_⟩
  · refine geometricTrackerStep_append_ghosts hδ ht (kinematicF 1) (kinematicQ 1 2)
      positionH Rmin 2 μprev Sprev Yvalid Yghost fun s hs j ↦ ?_
    dsimp only
    rcases Nat.lt_succ_iff.1 hs with hs1
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hs0
    · have hst1 : phase2Iterate (1 / 2) (1 / 2) 1 Rmin Yvalid 1
          (positionH.toEuclideanLin (phase1PredMean (kinematicF 1) μprev),
            positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 2) Sprev * positionHᵀ) =
          (μs, S₁) := by
        rw [hμ₀, hS₀, phase2Iterate_def, Function.iterate_one, hstep1]
      rw [hst1]
      have hmah_g : (6 : ℝ) < ProbabilityTheory.mahalanobisSq μs S₁ (Yghost j) := by
        rw [mahalanobisSq_diagonal hS₁_ne, Fin.sum_univ_three]
        fin_cases j
        · simp [Yghost, Yvalid, μs]; norm_num
        · simp [Yghost, Yvalid, μs]; norm_num
      linarith [hcut, hmah_g]
    · have hs_zero : s = 0 := Nat.lt_one_iff.1 hs0
      subst hs_zero
      have hst0 : phase2Iterate (1 / 2) (1 / 2) 1 Rmin Yvalid 0
          (positionH.toEuclideanLin (phase1PredMean (kinematicF 1) μprev),
            positionH * phase1PredCov (kinematicF 1) (kinematicQ 1 2) Sprev * positionHᵀ) =
          (μs, Ss) := by
        rw [hμ₀, hS₀, phase2Iterate_def, Function.iterate_zero, id_eq]
      rw [hst0]
      have hmah_g : (6 : ℝ) < ProbabilityTheory.mahalanobisSq μs Ss (Yghost j) := by
        rw [mahalanobisSq_diagonal hSs_ne, Fin.sum_univ_three]
        fin_cases j
        · simp [Yghost, Yvalid, μs]; norm_num
        · simp [Yghost, Yvalid, μs]; norm_num
      linarith [hcut, hmah_g]
  · rw [geometricTrackerStep_def]
    exact (posDef_kinematic_full_step (1 / 2) (1 / 2) 1 1 2
      hSprev hRmin 2 μprev (Fin.append Yvalid Yghost)).2.2.2.2

end LidarKinematics

/-! ### Section 3: High-Frequency Scalar Order Flow and Dynamic Regime Capture -/

section OrderFlowTracking

private lemma exp_scalar_lt_dropletThreshold_iff {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < dropletThreshold δ ν α) (μ₀ v y : ℝ) :
    Real.exp (-(1 / 2) * δ * (1 - δ) * (y - μ₀) ^ 2 / v) < dropletThreshold δ ν α ↔
      mahalanobisCutoffSq δ ν α < (y - μ₀) ^ 2 / v := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hc : -(1 / 2) * δ * (1 - δ) < 0 := by nlinarith [hδ.1, h1δ]
  have hsimp : -(1 / 2) * δ * (1 - δ) *
      (-(2 / (δ * (1 - δ))) * Real.log (dropletThreshold δ ν α)) =
      Real.log (dropletThreshold δ ν α) := by
    field_simp [hδ.1.ne', h1δ.ne']
  rw [← Real.lt_log_iff_exp_lt ht, mul_div_assoc, mahalanobisCutoffSq_def]
  nth_rw 1 [← hsimp]
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_of_nonpos_left h hc.le
  · exact mul_lt_mul_of_neg_left h hc

/-- Exact reduction of the 1D fixed-point droplet mean update `dropletUpdateMean` (with $n = 1$
observation) to `scalarDropletStep`. -/
theorem dropletUpdateMean_fin1_eq_scalarDropletStep (δ ν α μ₀ : ℝ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (y : ℝ) :
    dropletUpdateMean δ ν α (Matrix.of ![![v₀]]) (WithLp.toLp 2 ![μ₀])
        (fun _ : Fin 1 ↦ WithLp.toLp 2 ![y]) =
      WithLp.toLp 2 ![scalarDropletStep δ ν α μ₀ v₀ y] := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![v₀]]
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![μ₀]
  let Y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![y]
  have hS_eq : S = v₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hmah : ProbabilityTheory.mahalanobisSq μ S (Y 0) = (y - μ₀) ^ 2 / v₀ := by
    rw [hS_eq, ProbabilityTheory.mahalanobisSq_smul_left hv₀, ProbabilityTheory.mahalanobisSq_one,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
    simp [μ, Y, div_eq_inv_mul]
  set w : ℝ := Real.exp (-(1 / 2) * δ * (1 - δ) * (y - μ₀) ^ 2 / v₀)
  have hov : pointOverlap δ S μ (Y 0) = w := by
    rw [pointOverlap_def, hmah, ← mul_div_assoc]
  rw [dropletUpdateMean_def, scalarDropletStep_def, dropletTotalWeight_def, Fin.sum_univ_one,
    dropletPointWeight_def, hov]
  by_cases hlt : w < dropletThreshold δ ν α
  · rw [ite_eq_left hlt, ite_eq_left rfl, ite_eq_left hlt]
  · have hne : w ≠ 0 := Real.exp_ne_zero _
    rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_right hlt,
      Fin.sum_univ_one, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Single-step transient wick invariance**: whenever the squared standardized deviation exceeds
`mahalanobisCutoffSq δ ν α`, `scalarDropletStep` analytically ignores the tick and holds `μ₀`. -/
theorem scalarDropletStep_wick_invariance {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < dropletThreshold δ ν α) {μ₀ v₀ y : ℝ}
    (hwick : mahalanobisCutoffSq δ ν α < (y - μ₀) ^ 2 / v₀) :
    scalarDropletStep δ ν α μ₀ v₀ y = μ₀ := by
  rw [scalarDropletStep_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ((exp_scalar_lt_dropletThreshold_iff hδ ht μ₀ v₀ y).2
      hwick) h)]

/-- Base variance of `predictedVarSeq` at step `0`. -/
@[simp]
theorem predictedVarSeq_zero (v₀ Q : ℝ) : predictedVarSeq v₀ Q 0 = v₀ := by
  simp [predictedVarSeq_def]

/-- Linear step recurrence `predictedVarSeq v₀ Q (t + 1) = predictedVarSeq v₀ Q t + Q`. -/
theorem predictedVarSeq_succ (v₀ Q : ℝ) (t : ℕ) :
    predictedVarSeq v₀ Q (t + 1) = predictedVarSeq v₀ Q t + Q := by
  rw [predictedVarSeq_def, predictedVarSeq_def]
  push_cast
  ring

/-- Strict positivity of `predictedVarSeq v₀ Q t` when `0 < v₀` and `0 ≤ Q`. -/
theorem predictedVarSeq_pos {v₀ Q : ℝ} (hv₀ : 0 < v₀) (hQ : 0 ≤ Q) (t : ℕ) :
    0 < predictedVarSeq v₀ Q t := by
  rw [predictedVarSeq_def]
  positivity

/-- Under strictly positive process noise `0 < Q`, the standardized squared Mahalanobis distance
to a shifted level `μ_new` shrinks to `0` as `t → ∞`. -/
theorem tendsto_scalarMahalanobis_predictedVarSeq_zero (μ_new μ₀ v₀ : ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    Tendsto (fun t : ℕ ↦ (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q t) atTop (𝓝 0) := by
  have hvar : Tendsto (fun t : ℕ ↦ predictedVarSeq v₀ Q t) atTop atTop := by
    simpa [predictedVarSeq_def, add_comm] using
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hQ).atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp hvar).const_mul ((μ_new - μ₀) ^ 2)

/-- **First regime-capture step**: under positive process noise `0 < Q`, there exists a first step
`T` such that every prior step `s < T` exceeds `mahalanobisCutoffSq δ ν α` while step `T` falls
inside the expanding droplet and switches `scalarDropletStep` to `μ_new`. -/
theorem exists_regime_capture_step {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht₀ : 0 < dropletThreshold δ ν α) (ht₁ : dropletThreshold δ ν α < 1)
    (μ_new μ₀ v₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ T : ℕ,
      (∀ s < T, mahalanobisCutoffSq δ ν α < (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q s) ∧
      (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q T ≤ mahalanobisCutoffSq δ ν α ∧
      scalarDropletStep δ ν α μ₀ (predictedVarSeq v₀ Q T) μ_new = μ_new := by
  classical
  have hcut : 0 < mahalanobisCutoffSq δ ν α := mahalanobisCutoffSq_pos hδ ht₀ ht₁
  have hex : ∃ N : ℕ, (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q N ≤ mahalanobisCutoffSq δ ν α := by
    have hev := (tendsto_scalarMahalanobis_predictedVarSeq_zero μ_new μ₀ v₀ hQ).eventually
      (Iic_mem_nhds hcut)
    exact hev.exists
  let T := Nat.find hex
  have hT_le : (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q T ≤ mahalanobisCutoffSq δ ν α :=
    Nat.find_spec hex
  have hT_min : ∀ s < T,
      mahalanobisCutoffSq δ ν α < (μ_new - μ₀) ^ 2 / predictedVarSeq v₀ Q s :=
    fun s hs ↦ lt_of_not_ge (Nat.find_min hex hs)
  have hstep : scalarDropletStep δ ν α μ₀ (predictedVarSeq v₀ Q T) μ_new = μ_new := by
    rw [scalarDropletStep_def, ite_eq_right_iff.mpr]
    intro hlt
    rw [exp_scalar_lt_dropletThreshold_iff hδ ht₀] at hlt
    exact absurd hlt (not_lt.2 hT_le)
  exact ⟨T, hT_min, hT_le, hstep⟩

/-- **Multi-step wick invariance of `scalarTrackerSeq`**: while incoming standardized innovations
exceed `mahalanobisCutoffSq δ ν α`, the tracker preserves `μ₀` exactly (zero turnover) while its
variance inflates linearly as `predictedVarSeq v₀ Q t`. -/
theorem scalarTrackerSeq_wick_invariance {δ ν α : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < dropletThreshold δ ν α) (r : ℝ) {Q v₀ : ℝ} (_hv₀ : 0 < v₀) (_hQ : 0 ≤ Q)
    (y : ℕ → ℝ) (μ₀ : ℝ) (T : ℕ)
    (hwick : ∀ s < T, mahalanobisCutoffSq δ ν α < (y s - μ₀) ^ 2 / predictedVarSeq v₀ Q s) :
    ∀ t ≤ T, scalarTrackerSeq δ ν α r Q y μ₀ v₀ t = (μ₀, predictedVarSeq v₀ Q t) := by
  intro t htT
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_le : t ≤ T := Nat.le_trans (Nat.le_succ t) htT
    have ht_lt : t < T := Nat.lt_of_succ_le htT
    have hprev := ih ht_le
    rw [scalarTrackerSeq_succ]
    dsimp only
    rw [hprev, predictedVarSeq_succ]
    have hlt := (exp_scalar_lt_dropletThreshold_iff hδ ht μ₀ (predictedVarSeq v₀ Q t) (y t)).2
      (hwick t ht_lt)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]

/-- **Dynamic regime capture of `scalarTrackerSeq`**: under a persistent shifted level `μ_new ≠ μ₀`
and positive process noise `0 < Q`, the tracker holds `μ₀` across an initial transient phase
`0, …, T` and then captures `μ_new` at step `T + 1` via `unconstrainedScalarKalmanStep`. -/
theorem exists_scalarTrackerSeq_regime_capture {δ ν α r Q v₀ μ₀ μ_new : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ht₀ : 0 < dropletThreshold δ ν α) (ht₁ : dropletThreshold δ ν α < 1)
    (hv₀ : 0 < v₀) (hQ : 0 < Q) (hr : 0 ≤ r) (hshift : μ_new ≠ μ₀) :
    ∃ T : ℕ,
      (∀ t ≤ T, scalarTrackerSeq δ ν α r Q (fun _ ↦ μ_new) μ₀ v₀ t =
        (μ₀, predictedVarSeq v₀ Q t)) ∧
      (scalarTrackerSeq δ ν α r Q (fun _ ↦ μ_new) μ₀ v₀ (T + 1)).1 =
        unconstrainedScalarKalmanStep μ₀ (predictedVarSeq v₀ Q T) r μ_new ∧
      (scalarTrackerSeq δ ν α r Q (fun _ ↦ μ_new) μ₀ v₀ (T + 1)).1 ≠ μ₀ := by
  obtain ⟨T, hbefore, hcap, _⟩ :=
    exists_regime_capture_step hδ ht₀ ht₁ μ_new μ₀ v₀ hQ
  have hinv := scalarTrackerSeq_wick_invariance hδ ht₀ r hv₀ hQ.le (fun _ ↦ μ_new) μ₀ T hbefore
  have hT := hinv T le_rfl
  have hnot : ¬ Real.exp (-(1 / 2) * δ * (1 - δ) * (μ_new - μ₀) ^ 2 /
      predictedVarSeq v₀ Q T) < dropletThreshold δ ν α := by
    rw [exp_scalar_lt_dropletThreshold_iff hδ ht₀]
    exact not_lt.2 hcap
  have hsucc : (scalarTrackerSeq δ ν α r Q (fun _ ↦ μ_new) μ₀ v₀ (T + 1)).1 =
      unconstrainedScalarKalmanStep μ₀ (predictedVarSeq v₀ Q T) r μ_new := by
    rw [scalarTrackerSeq_succ]
    dsimp only
    rw [hT, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hne : unconstrainedScalarKalmanStep μ₀ (predictedVarSeq v₀ Q T) r μ_new ≠ μ₀ := by
    have hvT : 0 < predictedVarSeq v₀ Q T := predictedVarSeq_pos hv₀ hQ.le T
    have hden : 0 < predictedVarSeq v₀ Q T + r := add_pos_of_pos_of_nonneg hvT hr
    have hgain : 0 < predictedVarSeq v₀ Q T / (predictedVarSeq v₀ Q T + r) := div_pos hvT hden
    rw [unconstrainedScalarKalmanStep_def]
    intro heq
    have hprod : (predictedVarSeq v₀ Q T / (predictedVarSeq v₀ Q T + r)) * (μ_new - μ₀) = 0 := by
      linarith
    rcases mul_eq_zero.1 hprod with hg0 | hd0
    · exact hgain.ne' hg0
    · exact hshift (sub_eq_zero.1 hd0)
  exact ⟨T, hinv, hsucc, by rw [hsucc]; exact hne⟩

/-- Concrete ETH-USD high-frequency order-flow witness: a transient liquidation wick at `2092` is
suppressed by `scalarDropletStep` while shifting `unconstrainedScalarKalmanStep` to `2100`; under
a persistent `+10` shift to `2118`, `scalarTrackerSeq` holds `2108` through `t = 0, 1, 2` while
`unconstrainedScalarKalmanSeq` jumps at `t = 1` to `2113`, and then captures the new regime at
`t = 3`. -/
theorem eth_orderflow_wick_and_capture_witness :
    let y : ℕ → ℝ := fun _ ↦ 2118
    scalarDropletStep (1 / 2) (1 / 2) 1 2108 1 2092 = 2108 ∧
      unconstrainedScalarKalmanStep 2108 1 1 2092 = 2100 ∧
      unconstrainedScalarKalmanStep 2108 1 1 2092 ≠ 2108 ∧
      (∀ t ≤ 2, scalarTrackerSeq (1 / 2) (1 / 2) 1 1 10 y 2108 1 t =
        (2108, predictedVarSeq 1 10 t)) ∧
      (unconstrainedScalarKalmanSeq 1 10 y 2108 1 1).1 = 2113 ∧
      (unconstrainedScalarKalmanSeq 1 10 y 2108 1 1).1 ≠ 2108 ∧
      (scalarTrackerSeq (1 / 2) (1 / 2) 1 1 10 y 2108 1 3).1 =
        unconstrainedScalarKalmanStep 2108 (predictedVarSeq 1 10 2) 1 2118 ∧
      (scalarTrackerSeq (1 / 2) (1 / 2) 1 1 10 y 2108 1 3).1 ≠ 2108 := by
  intro y
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : 0 < dropletThreshold (1 / 2) (1 / 2) 1 := by
    rw [dropletThreshold_def]; norm_num
  have hcut_lo : 5.5 < mahalanobisCutoffSq (1 / 2) (1 / 2) 1 :=
    mahalanobisCutoffSq_half_half_one_bounds.1
  have hcut_hi : mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < 6 :=
    mahalanobisCutoffSq_half_half_one_bounds.2
  have hsingle : scalarDropletStep (1 / 2) (1 / 2) 1 2108 1 2092 = 2108 := by
    refine scalarDropletStep_wick_invariance hδ ht ?_
    linarith [hcut_hi]
  have hk_wick : unconstrainedScalarKalmanStep 2108 1 1 2092 = 2100 := by
    rw [unconstrainedScalarKalmanStep_def]; norm_num
  have hwick : ∀ s < 2,
      mahalanobisCutoffSq (1 / 2) (1 / 2) 1 < (y s - 2108) ^ 2 / predictedVarSeq 1 10 s := by
    intro s hs
    have hlt_8 : (8 : ℝ) < (y s - 2108) ^ 2 / predictedVarSeq 1 10 s := by
      rw [predictedVarSeq_def]
      rcases Nat.lt_succ_iff.1 hs with hs1
      rcases Nat.eq_or_lt_of_le hs1 with rfl | hs0
      · norm_num [y]
      · have hs_zero : s = 0 := Nat.lt_one_iff.1 hs0
        subst hs_zero
        norm_num [y]
    linarith [hcut_hi]
  have hhold := scalarTrackerSeq_wick_invariance hδ ht 1 (by norm_num) (by norm_num) y 2108 2 hwick
  have h2 := hhold 2 le_rfl
  have hcap_ineq : (y 2 - 2108) ^ 2 / predictedVarSeq 1 10 2 ≤
      mahalanobisCutoffSq (1 / 2) (1 / 2) 1 := by
    have hval : (y 2 - 2108) ^ 2 / predictedVarSeq 1 10 2 = 100 / 21 := by
      rw [predictedVarSeq_def]; norm_num [y]
    linarith [hcut_lo]
  have hnot : ¬ Real.exp (-(1 / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) * (y 2 - 2108) ^ 2 /
      predictedVarSeq 1 10 2) < dropletThreshold (1 / 2) (1 / 2) 1 := by
    rw [exp_scalar_lt_dropletThreshold_iff hδ ht]
    exact not_lt.2 hcap_ineq
  have hcap3 : (scalarTrackerSeq (1 / 2) (1 / 2) 1 1 10 y 2108 1 3).1 =
      unconstrainedScalarKalmanStep 2108 (predictedVarSeq 1 10 2) 1 2118 := by
    rw [scalarTrackerSeq_succ]
    dsimp only
    rw [h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hcap3_val : (scalarTrackerSeq (1 / 2) (1 / 2) 1 1 10 y 2108 1 3).1 = 23293 / 11 := by
    rw [hcap3, unconstrainedScalarKalmanStep_def, predictedVarSeq_def]; norm_num
  have huk1 : (unconstrainedScalarKalmanSeq 1 10 y 2108 1 1).1 = 2113 := by
    rw [unconstrainedScalarKalmanSeq_succ, unconstrainedScalarKalmanSeq_zero]
    dsimp only
    rw [unconstrainedScalarKalmanStep_def]; norm_num [y]
  refine ⟨hsingle, hk_wick, by rw [hk_wick]; norm_num, hhold, huk1,
    by rw [huk1]; norm_num, hcap3, by rw [hcap3_val]; norm_num⟩

end OrderFlowTracking

end Papers.arxiv_2603_13613

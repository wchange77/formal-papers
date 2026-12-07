module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_04232.AlgorithmEquivalence
public import Papers.arxiv_2511_04232.CurvatureAndCoercivity
public import Papers.arxiv_2511_04232.Defs
public import Papers.arxiv_2511_04232.PseudoHuberAndNoise

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stochastic and Deterministic Convergence Counterexamples for Diag-OCP

Formalizes the stochastic and deterministic `Fin 2` counterexamples to the unrepaired convergence
statement in Section 4 (`\label{ass:main}`, `\label{ass:a1}`–`\label{ass:a5}`) of Jindi Zhong,
Ziyuan Guo, Hongxia Wang, and Huanshui Zhang,
*"An Efficient Algorithm for Learning-Based Visual Localization"* (`arXiv:2511.04232v1`), inside
`Papers.arxiv_2511_04232`.

## Main declarations

* **Rate refutation helper**: `not_exists_inv_rate_of_pos_lower_bound`.
* **Stochastic `Fin 2` Rademacher counterexample**: `unitVec0Fin2`, `rademacherGradNoiseFin2`,
  `stochDiagOcpIter`, `stochDiagOcpGrad`, `stochDiagOcpHistSigma`,
  `disproof_unrepaired_convergence_stochastic_fin2`.
* **Deterministic `Fin 2` period-`2` cycle counterexample**: `detPeriodTwoInit`,
  `detPeriodTwoIter`, `detPeriodTwoIter_succ`,
  `norm_gradient_scaledPseudoHuber3_detPeriodTwoIter_sq`,
  `disproof_unrepaired_convergence_deterministic_fin2`.
-/

public section

namespace Papers.arxiv_2511_04232

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### Stochastic disproof of unrepaired convergence on `EuclideanSpace ℝ (Fin 2)` -/

section StochasticCounterexample

/-- Any sequence `u : ℕ → ℝ` uniformly bounded below by `c₀ > 0` for all `k ≥ 1` cannot satisfy an
`\mathcal{O}(1 / T)` minimum-iterate decay bound `\min_{1 \le k \le T} u_k \le C / T`. -/
theorem not_exists_inv_rate_of_pos_lower_bound {u : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hu : ∀ k, 1 ≤ k → c₀ ≤ u k) :
    ¬ ∃ C : ℝ, ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) u ≤ C / (T : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C / c₀)
  set T : ℕ := max N 1
  have hT : 1 ≤ T := le_max_right N 1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hNT : (N : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
  have hdiv_lt : C / (T : ℝ) < c₀ := by
    rw [div_lt_iff₀ hT_pos]; have h1 : C < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hN; nlinarith
  have hinf_ge : c₀ ≤ (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) u :=
    Finset.le_inf' (Finset.nonempty_Icc.mpr hT) u fun k hk ↦ hu k (Finset.mem_Icc.mp hk).1
  linarith [hC T hT]

/-- First standard basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def unitVec0Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional expansion of `unitVec0Fin2`. -/
theorem unitVec0Fin2_def : unitVec0Fin2 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem norm_unitVec0Fin2 : ‖unitVec0Fin2‖ = 1 := by
  have hsq : ‖unitVec0Fin2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [unitVec0Fin2_def]
  nlinarith [norm_nonneg unitVec0Fin2]

/-- Unit-variance independent Rademacher gradient noise `\zeta_k(\omega) = \xi_k(\omega) e_0` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def rademacherGradNoiseFin2 (k : ℕ) (ω : FairCoinSeq) :
    EuclideanSpace ℝ (Fin 2) :=
  rademacherCoord k ω • unitVec0Fin2

/-- Definitional expansion of `rademacherGradNoiseFin2`. -/
theorem rademacherGradNoiseFin2_def (k : ℕ) (ω : FairCoinSeq) :
    rademacherGradNoiseFin2 k ω = rademacherCoord k ω • unitVec0Fin2 := rfl

/-- Measurability of `rademacherGradNoiseFin2 k`. -/
theorem measurable_rademacherGradNoiseFin2 (k : ℕ) : Measurable (rademacherGradNoiseFin2 k) :=
  (measurable_rademacherCoord k).smul_const unitVec0Fin2

@[simp, grind =]
theorem norm_rademacherGradNoiseFin2 (k : ℕ) (ω : FairCoinSeq) :
    ‖rademacherGradNoiseFin2 k ω‖ = 1 := by
  rw [rademacherGradNoiseFin2_def, norm_smul, Real.norm_eq_abs, abs_rademacherCoord,
    norm_unitVec0Fin2, mul_one]

private lemma diagOcpFirstMomentHat_zero_decay {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) : diagOcpFirstMomentHat 0 g k = g k := by
  rcases k with _ | m; · omega
  rw [diagOcpFirstMomentHat_succ_eq, diagOcpFirstMoment_succ, zero_pow (Nat.succ_ne_zero m),
    sub_zero, inv_one, one_smul, zero_smul, zero_add, one_smul]

private lemma diagOcpSecondMomentHat_zero_decay {d : ℕ} (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : 1 ≤ k) : diagOcpSecondMomentHat 0 H k = H k := by
  rcases k with _ | m; · omega
  rw [diagOcpSecondMomentHat_succ, diagOcpSecondMoment_succ, zero_pow (Nat.succ_ne_zero m),
    sub_zero, inv_one, one_smul, zero_smul, zero_add, one_smul]

/-- Closed-loop stochastic Diag-OCP iterate trajectory `x_k(\omega)` on `EuclideanSpace ℝ (Fin 2)`
for `pseudoHuber` with `\beta_1 = \beta_2 = 0`, unit-variance Rademacher gradient noise, and
identity clipped Hessian estimates `H_k = I`. -/
@[expose] noncomputable def stochDiagOcpIter (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ)
    (ω : FairCoinSeq) : EuclideanSpace ℝ (Fin 2) :=
  (diagOcpFeedback M 0 0 unitVec0Fin2
    (fun j y ↦ gradient pseudoHuber y + rademacherGradNoiseFin2 j ω) (fun _ _ ↦ 1) k).1

/-- Definitional expansion of `stochDiagOcpIter`. -/
theorem stochDiagOcpIter_def (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (ω : FairCoinSeq) :
    stochDiagOcpIter M k ω = (diagOcpFeedback M 0 0 unitVec0Fin2
      (fun j y ↦ gradient pseudoHuber y + rademacherGradNoiseFin2 j ω) (fun _ _ ↦ 1) k).1 := rfl

/-- Realized stochastic gradient `g_k(\omega) = \nabla f(x_k(\omega)) + \zeta_k(\omega)` along
`stochDiagOcpIter`. -/
@[expose] noncomputable def stochDiagOcpGrad (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ)
    (ω : FairCoinSeq) : EuclideanSpace ℝ (Fin 2) :=
  gradient pseudoHuber (stochDiagOcpIter M k ω) + rademacherGradNoiseFin2 k ω

/-- Definitional expansion of `stochDiagOcpGrad`. -/
theorem stochDiagOcpGrad_def (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (ω : FairCoinSeq) :
    stochDiagOcpGrad M k ω =
      gradient pseudoHuber (stochDiagOcpIter M k ω) + rademacherGradNoiseFin2 k ω := rfl

@[simp, grind =]
theorem stochDiagOcpIter_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (ω : FairCoinSeq) :
    stochDiagOcpIter M 0 ω = unitVec0Fin2 := by rw [stochDiagOcpIter_def, diagOcpFeedback_zero]

@[simp, grind =]
theorem stochDiagOcpIter_one (M : Matrix (Fin 2) (Fin 2) ℝ) (ω : FairCoinSeq) :
    stochDiagOcpIter M 1 ω = unitVec0Fin2 := by
  rw [stochDiagOcpIter_def, diagOcpFeedback_traj_eq, diagOcpTraj_one]

private lemma stochDiagOcpIter_succ_raw (M : Matrix (Fin 2) (Fin 2) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : FairCoinSeq) :
    stochDiagOcpIter M (k + 1) ω =
      stochDiagOcpIter M k ω - diagOcpDir M 1 (stochDiagOcpGrad M k ω) k := by
  rcases k with _ | m; · omega
  have htr := diagOcpFeedback_traj_eq M 0 0 unitVec0Fin2
    (fun j y ↦ gradient pseudoHuber y + rademacherGradNoiseFin2 j ω) (fun _ _ ↦ 1)
  rw [stochDiagOcpIter_def, htr (m + 2), diagOcpTraj_succ_succ, ← htr (m + 1),
    ← stochDiagOcpIter_def, diagOcpSecondMomentHat_zero_decay _ (Nat.succ_pos m),
    diagOcpFirstMomentHat_zero_decay _ (Nat.succ_pos m), ← stochDiagOcpIter_def,
    ← stochDiagOcpGrad_def]

/-- Closed-form one-step decomposition of `stochDiagOcpIter` for `k ≥ 1` whenever
`‖1 - M‖ < 1`. -/
theorem stochDiagOcpIter_succ_of_norm_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ‖1 - M‖ < 1)
    {k : ℕ} (hk : 1 ≤ k) (ω : FairCoinSeq) :
    stochDiagOcpIter M (k + 1) ω =
      (stochDiagOcpIter M k ω - Matrix.toEuclideanLin (diagOcpGamma M 1 k)
          (gradient pseudoHuber (stochDiagOcpIter M k ω))) -
        rademacherCoord k ω • Matrix.toEuclideanLin (diagOcpGamma M 1 k) unitVec0Fin2 := by
  have hM1 : ‖1 - M * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ < 1 := by simpa using hM
  rw [stochDiagOcpIter_succ_raw M hk ω, diagOcpDir_eq_diagOcpGamma hM1, stochDiagOcpGrad_def,
    rademacherGradNoiseFin2_def, map_add, map_smul, sub_add_eq_sub_sub]

/-- Causal adaptedness: for every `k : ℕ`, `stochDiagOcpIter M k` depends only on coins
`\omega_0, \dots, \omega_{k-1}` and is `pastCoinsSigma k`-measurable. -/
theorem measurable_stochDiagOcpIter_pastCoinsSigma (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ k : ℕ, Measurable[pastCoinsSigma k] (stochDiagOcpIter M k)
  | 0 => by
    rw [show stochDiagOcpIter M 0 = fun _ ↦ unitVec0Fin2 from funext (stochDiagOcpIter_zero M)]
    exact measurable_const
  | 1 => by
    rw [show stochDiagOcpIter M 1 = fun _ ↦ unitVec0Fin2 from funext (stochDiagOcpIter_one M)]
    exact measurable_const
  | m + 2 => by
    have ih : Measurable[pastCoinsSigma (m + 2)] (stochDiagOcpIter M (m + 1)) :=
      (measurable_stochDiagOcpIter_pastCoinsSigma M (m + 1)).mono
        (pastCoinsSigma_mono (Nat.le_succ (m + 1))) le_rfl
    have hgrad : Measurable[pastCoinsSigma (m + 2)]
        (fun ω ↦ gradient pseudoHuber (stochDiagOcpIter M (m + 1) ω)) :=
      continuous_gradient_pseudoHuber.measurable.comp ih
    have hnoise : Measurable[pastCoinsSigma (m + 2)] (rademacherGradNoiseFin2 (m + 1)) :=
      (measurable_rademacherCoord_pastCoinsSigma (Nat.lt_succ_self (m + 1))).smul_const
        unitVec0Fin2
    let S : Matrix (Fin 2) (Fin 2) ℝ := ∑ i ∈ Finset.range (m + 2), (1 - M * 1) ^ i * M
    have hlin_meas : Measurable (Matrix.toEuclideanLin S) :=
      (Matrix.toEuclideanLin S).continuous_of_finiteDimensional.measurable
    have hstep : stochDiagOcpIter M (m + 2) = fun ω ↦ stochDiagOcpIter M (m + 1) ω -
        Matrix.toEuclideanLin S
          (gradient pseudoHuber (stochDiagOcpIter M (m + 1) ω) +
            rademacherGradNoiseFin2 (m + 1) ω) := by
      ext ω
      rw [stochDiagOcpIter_succ_raw M (Nat.succ_pos m) ω, diagOcpDir_eq_sum_pow,
        stochDiagOcpGrad_def]
      simp only [S, map_sum, LinearMap.sum_apply, Nat.succ_eq_add_one]
    rw [hstep]; exact ih.sub (hlin_meas.comp (hgrad.add hnoise))

/-- Measurability of `stochDiagOcpIter M k` on `FairCoinSeq`. -/
theorem measurable_stochDiagOcpIter (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    Measurable (stochDiagOcpIter M k) :=
  (measurable_stochDiagOcpIter_pastCoinsSigma M k).mono (pastCoinsSigma_le k) le_rfl

/-- Historical `\sigma`-algebra `\mathcal{F}_{k-1} = \sigma(\{g_j, H_j\}_{j=1}^{k-1})` generated by
past stochastic gradients and Hessian estimates up to step `k - 1`. -/
@[expose, implicit_reducible]
noncomputable def stochDiagOcpHistSigma (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    MeasurableSpace FairCoinSeq :=
  ⨆ j ∈ Finset.Icc 1 (k - 1),
    (MeasurableSpace.comap (stochDiagOcpGrad M j) inferInstance ⊔
      MeasurableSpace.comap (fun _ : FairCoinSeq ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance)

/-- Definitional expansion of `stochDiagOcpHistSigma`. -/
theorem stochDiagOcpHistSigma_def (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    stochDiagOcpHistSigma M k = ⨆ j ∈ Finset.Icc 1 (k - 1),
      (MeasurableSpace.comap (stochDiagOcpGrad M j) inferInstance ⊔
        MeasurableSpace.comap
          (fun _ : FairCoinSeq ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance) := rfl

/-- The historical `\sigma`-algebra `stochDiagOcpHistSigma M k` is contained in `pastCoinsSigma k`.
-/
theorem stochDiagOcpHistSigma_le_pastCoinsSigma (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    stochDiagOcpHistSigma M k ≤ pastCoinsSigma k := by
  rw [stochDiagOcpHistSigma_def]
  refine iSup₂_le fun j hj ↦ sup_le ?_ ?_
  · have hjk : j < k := by
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2; omega
    have hx_meas : Measurable[pastCoinsSigma k] (stochDiagOcpIter M j) :=
      (measurable_stochDiagOcpIter_pastCoinsSigma M j).mono (pastCoinsSigma_mono hjk.le) le_rfl
    have hg_meas : Measurable[pastCoinsSigma k] (stochDiagOcpGrad M j) :=
      (continuous_gradient_pseudoHuber.measurable.comp hx_meas).add
        ((measurable_rademacherCoord_pastCoinsSigma hjk).smul_const unitVec0Fin2)
    exact hg_meas.comap_le
  · exact (measurable_const : Measurable[pastCoinsSigma k]
      fun _ : FairCoinSeq ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)).comap_le

private lemma div_add_one_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (s + 1) ≤ t / (t + 1) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma half_norm_grad_sub_add_ge {d : ℕ} (u b : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (‖b‖ ^ 2 / (‖b‖ ^ 2 + 1)) ≤
      (1 / 2 : ℝ) * ‖gradient pseudoHuber (u - b)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖gradient pseudoHuber (u + b)‖ ^ 2 := by
  have h2b : 2 * ‖b‖ ≤ ‖u - b‖ + ‖u + b‖ := by
    calc
      2 * ‖b‖ = ‖(2 : ℝ) • b‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = ‖(u + b) - (u - b)‖ := by rw [show (u + b) - (u - b) = (2 : ℝ) • b by module]
      _ ≤ ‖u + b‖ + ‖u - b‖ := norm_sub_le _ _
      _ = ‖u - b‖ + ‖u + b‖ := add_comm _ _
  have hmax : ‖b‖ ≤ ‖u - b‖ ∨ ‖b‖ ≤ ‖u + b‖ := by by_contra h; push Not at h; linarith
  rcases hmax with h1 | h2
  · have hdom := div_add_one_mono (sq_nonneg ‖b‖) (pow_le_pow_left₀ (norm_nonneg b) h1 2)
    rw [norm_gradient_pseudoHuber_sq, norm_gradient_pseudoHuber_sq]
    linarith [show 0 ≤ ‖u + b‖ ^ 2 / (‖u + b‖ ^ 2 + 1) by positivity]
  · have hdom := div_add_one_mono (sq_nonneg ‖b‖) (pow_le_pow_left₀ (norm_nonneg b) h2 2)
    rw [norm_gradient_pseudoHuber_sq, norm_gradient_pseudoHuber_sq]
    linarith [show 0 ≤ ‖u - b‖ ^ 2 / (‖u - b‖ ^ 2 + 1) by positivity]

private lemma norm_diagOcpGamma_one_unitVec0Fin2_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ‖1 - M‖ < 1) (k : ℕ) :
    1 - ‖1 - M‖ ≤ ‖Matrix.toEuclideanLin (diagOcpGamma M 1 k) unitVec0Fin2‖ := by
  have hgamma : diagOcpGamma M 1 k = 1 - (1 - M) ^ (k + 1) := by simp
  rw [hgamma, map_sub, LinearMap.sub_apply]
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) unitVec0Fin2 = unitVec0Fin2 :=
    PiLp.ext fun i ↦ by
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ unitVec0Fin2.ofLp) i = _; rw [Matrix.one_mulVec]
  rw [h1]
  have hop : ‖Matrix.toEuclideanLin ((1 - M) ^ (k + 1)) unitVec0Fin2‖ ≤ ‖(1 - M) ^ (k + 1)‖ := by
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) ((1 - M) ^ (k + 1))) unitVec0Fin2
    rw [norm_unitVec0Fin2, mul_one] at hle
    exact hle
  have hpow : ‖(1 - M) ^ (k + 1)‖ ≤ ‖1 - M‖ :=
    (norm_pow_le' _ (Nat.succ_pos k)).trans
      (pow_le_of_le_one (norm_nonneg _) hM.le (Nat.succ_ne_zero k))
  have hrev := norm_sub_norm_le unitVec0Fin2
    (Matrix.toEuclideanLin ((1 - M) ^ (k + 1)) unitVec0Fin2)
  rw [norm_unitVec0Fin2] at hrev; linarith

private lemma integral_past_mul_coord_indicator (k : ℕ) (b₀ : Bool)
    {g : FairCoinSeq → ℝ} (hg_past : Measurable[pastCoinsSigma k] g)
    (hg_int : Integrable g fairCoinSeqMeasure) :
    Integrable (fun ω ↦ g ω * (if ω k = b₀ then (1 : ℝ) else 0)) fairCoinSeqMeasure ∧
      ∫ ω, g ω * (if ω k = b₀ then (1 : ℝ) else 0) ∂fairCoinSeqMeasure =
        (1 / 2 : ℝ) * ∫ ω, g ω ∂fairCoinSeqMeasure := by
  let ind : FairCoinSeq → ℝ := fun ω ↦ if ω k = b₀ then 1 else 0
  have hind_meas : Measurable ind :=
    (Measurable.of_discrete (f := fun s : Bool ↦ if s = b₀ then (1 : ℝ) else 0)).comp
      (measurable_pi_apply k)
  have hind_int : Integrable ind fairCoinSeqMeasure :=
    Integrable.of_bound hind_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hind_le : MeasurableSpace.comap ind inferInstance ≤
      MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω k) inferInstance := by
    change MeasurableSpace.comap
      ((fun s : Bool ↦ if s = b₀ then (1 : ℝ) else 0) ∘ fun ω : FairCoinSeq ↦ ω k)
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete).comap_le
  have hindep : ProbabilityTheory.IndepFun g ind fairCoinSeqMeasure :=
    ProbabilityTheory.indep_of_indep_of_le (indep_coord_pastCoinsSigma k).symm hg_past.comap_le
      hind_le
  have hint_ind : ∫ ω, ind ω ∂fairCoinSeqMeasure = 1 / 2 := by
    have h := integral_comp_coord_fairCoinSeqMeasure k
      (fun s : Bool ↦ if s = b₀ then (1 : ℝ) else 0)
    cases b₀ <;> norm_num at h <;> exact h
  refine ⟨hindep.integrable_mul hg_int hind_int, ?_⟩
  change ∫ ω, (g * ind) ω ∂fairCoinSeqMeasure = _
  rw [hindep.integral_mul_eq_mul_integral hg_int.aestronglyMeasurable hind_int.aestronglyMeasurable,
    hint_ind, mul_comm]

private lemma integral_norm_grad_sub_rademacher_ge (k : ℕ)
    {a : FairCoinSeq → EuclideanSpace ℝ (Fin 2)} (ha_past : Measurable[pastCoinsSigma k] a)
    (b : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * (‖b‖ ^ 2 / (‖b‖ ^ 2 + 1)) ≤
      ∫ ω, ‖gradient pseudoHuber (a ω - rademacherCoord k ω • b)‖ ^ 2 ∂fairCoinSeqMeasure := by
  let gMinus : FairCoinSeq → ℝ := fun ω ↦ ‖gradient pseudoHuber (a ω - b)‖ ^ 2
  let gPlus : FairCoinSeq → ℝ := fun ω ↦ ‖gradient pseudoHuber (a ω + b)‖ ^ 2
  have hdecomp : ∀ ω, ‖gradient pseudoHuber (a ω - rademacherCoord k ω • b)‖ ^ 2 =
      gMinus ω * (if ω k = true then 1 else 0) +
        gPlus ω * (if ω k = false then 1 else 0) := fun ω ↦ by
    cases h : ω k <;> simp [gMinus, gPlus, rademacherCoord_def, h, sub_neg_eq_add]
  have hgM_past : Measurable[pastCoinsSigma k] gMinus :=
    (((continuous_gradient_pseudoHuber.comp
      (continuous_id.sub continuous_const)).norm).pow 2).measurable.comp ha_past
  have hgP_past : Measurable[pastCoinsSigma k] gPlus :=
    (((continuous_gradient_pseudoHuber.comp
      (continuous_id.add continuous_const)).norm).pow 2).measurable.comp ha_past
  have hgM_int : Integrable gMinus fairCoinSeqMeasure :=
    Integrable.of_bound (hgM_past.mono (pastCoinsSigma_le k) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        dsimp only [gMinus]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_gradient_pseudoHuber_le_one (a ω - b),
          norm_nonneg (gradient pseudoHuber (a ω - b))])
  have hgP_int : Integrable gPlus fairCoinSeqMeasure :=
    Integrable.of_bound (hgP_past.mono (pastCoinsSigma_le k) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        dsimp only [gPlus]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_gradient_pseudoHuber_le_one (a ω + b),
          norm_nonneg (gradient pseudoHuber (a ω + b))])
  obtain ⟨hp1, hm1⟩ := integral_past_mul_coord_indicator k true hgM_past hgM_int
  obtain ⟨hp2, hm2⟩ := integral_past_mul_coord_indicator k false hgP_past hgP_int
  simp_rw [hdecomp]
  rw [integral_add hp1 hp2, hm1, hm2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hgM_int.const_mul _) (hgP_int.const_mul _)]
  set c : ℝ := (1 / 2 : ℝ) * (‖b‖ ^ 2 / (‖b‖ ^ 2 + 1))
  calc
    c = ∫ _, c ∂fairCoinSeqMeasure := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, ((1 / 2 : ℝ) * gMinus ω + (1 / 2 : ℝ) * gPlus ω) ∂fairCoinSeqMeasure :=
      integral_mono (integrable_const c) ((hgM_int.const_mul _).add (hgP_int.const_mul _))
        fun ω ↦ half_norm_grad_sub_add_ge (a ω) b

/-- **Stochastic disproof of unrepaired non-asymptotic convergence on `Fin 2`**: on `d = 2` with
`f = pseudoHuber`, `\beta_1 = 0`, `\beta_2 = 0`, `x_{\mathrm{init}} = e_0`, unit-variance i.i.d.
Rademacher gradient noise `\zeta_k`, zero Hessian noise `\varepsilon_k = 0`, and identity clipped
Hessian `H_k = I` (`\mu = G_d = 1`), for **every** tunable matrix `M : Matrix (Fin 2) (Fin 2) ℝ`
satisfying `‖1 - M‖ < 1`, all five standing assumptions `(A1)`–`(A5)` hold simultaneously while
`\mathbb{E}[\|\nabla f(x_k)\|^2]` stays uniformly bounded below by a positive constant `c_0 > 0`,
refuting `\min_{1 \le k \le T} \mathbb{E}[\|\nabla f(x_k)\|^2] \le C / T`. -/
theorem disproof_unrepaired_convergence_stochastic_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ‖1 - M‖ < 1) :
    let x := stochDiagOcpIter M
    let g := stochDiagOcpGrad M
    let ζ := rademacherGradNoiseFin2
    let ε : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    (Differentiable ℝ (pseudoHuber (d := 2)) ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2),
        ‖gradient pseudoHuber u - gradient pseudoHuber v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 1 ≤ pseudoHuber u)) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 2), ‖gradient pseudoHuber u‖ ≤ 1) ∧
      (∀ k, 1 ≤ k → ∀ ω, ‖g k ω‖ ≤ 2) ∧
      (∀ k, 1 ≤ k →
        Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure ∧
          ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1)) ∧
    (∀ k, 1 ≤ k →
      Measurable[pastCoinsSigma k] (x k) ∧
      stochDiagOcpHistSigma M k ≤ pastCoinsSigma k ∧
      fairCoinSeqMeasure[ζ k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      fairCoinSeqMeasure[ε k | MeasurableSpace.comap (x k) inferInstance] =ᵐ[fairCoinSeqMeasure]
        0 ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ζ k) inferInstance)
        (stochDiagOcpHistSigma M k) fairCoinSeqMeasure ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ε k) inferInstance)
        (stochDiagOcpHistSigma M k) fairCoinSeqMeasure) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      (H k ω - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H k ω).PosSemidef) ∧
    (∀ k, 1 ≤ k → ∀ ω, ‖1 - M * diagOcpSecondMomentHat 0 (fun j ↦ H j ω) k‖ < 1) ∧
    (∀ k, 1 ≤ k →
      Integrable (fun ω ↦ ‖gradient pseudoHuber (x k ω)‖ ^ 2) fairCoinSeqMeasure) ∧
    (∃ c₀ > 0, ∀ k, 1 ≤ k →
      c₀ ≤ ∫ ω, ‖gradient pseudoHuber (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ∧
    ¬ ∃ C : ℝ, ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ ω, ‖gradient pseudoHuber (x k ω)‖ ^ 2 ∂fairCoinSeqMeasure) ≤
          C / (T : ℝ) := by
  dsimp only
  set r : ℝ := 1 - ‖1 - M‖
  have hr_pos : 0 < r := sub_pos.mpr hM
  set c₀ : ℝ := min (1 / 2) ((1 / 2) * (r ^ 2 / (r ^ 2 + 1)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hlower : ∀ k, 1 ≤ k →
      c₀ ≤ ∫ ω, ‖gradient pseudoHuber (stochDiagOcpIter M k ω)‖ ^ 2 ∂fairCoinSeqMeasure := by
    intro k hk; rcases k with _ | m; · omega
    cases m with
    | zero =>
      have h1 : ∀ ω,
          ‖gradient pseudoHuber (stochDiagOcpIter M 1 ω)‖ ^ 2 = (1 / 2 : ℝ) := fun ω ↦ by
        rw [stochDiagOcpIter_one, norm_gradient_pseudoHuber_sq, norm_unitVec0Fin2]; norm_num
      simp_rw [h1]; rw [integral_const, probReal_univ, one_smul]; exact min_le_left _ _
    | succ n =>
      set k' : ℕ := n + 1
      let a : FairCoinSeq → EuclideanSpace ℝ (Fin 2) := fun ω ↦ stochDiagOcpIter M k' ω -
        Matrix.toEuclideanLin (diagOcpGamma M 1 k')
          (gradient pseudoHuber (stochDiagOcpIter M k' ω))
      let b : EuclideanSpace ℝ (Fin 2) :=
        Matrix.toEuclideanLin (diagOcpGamma M 1 k') unitVec0Fin2
      simp_rw [stochDiagOcpIter_succ_of_norm_lt_one hM (show 1 ≤ k' from Nat.succ_pos n)]
      have hx_past := measurable_stochDiagOcpIter_pastCoinsSigma M k'
      have hlin_meas : Measurable (Matrix.toEuclideanLin (diagOcpGamma M 1 k')) :=
        (Matrix.toEuclideanLin (diagOcpGamma M 1 k')).continuous_of_finiteDimensional.measurable
      have ha_past : Measurable[pastCoinsSigma k'] a :=
        hx_past.sub (hlin_meas.comp (continuous_gradient_pseudoHuber.measurable.comp hx_past))
      have hb_sq_ge : r ^ 2 ≤ ‖b‖ ^ 2 :=
        pow_le_pow_left₀ hr_pos.le (norm_diagOcpGamma_one_unitVec0Fin2_ge hM k') 2
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        (div_add_one_mono (sq_nonneg r) hb_sq_ge) (by norm_num)).trans
        (integral_norm_grad_sub_rademacher_ge k' ha_past b))
  refine ⟨⟨differentiable_pseudoHuber, lipschitz_gradient_pseudoHuber, one_le_pseudoHuber⟩,
    ⟨norm_gradient_pseudoHuber_le_one, fun k _ ω ↦ ?_, fun k _ ↦ ?_⟩,
    fun k _ ↦ ?_, fun _ _ _ ↦ by simp [Matrix.PosSemidef.zero],
    fun k hk _ ↦ by rw [diagOcpSecondMomentHat_zero_decay _ hk, Matrix.mul_one]; exact hM,
    fun k _ ↦ ?_, ⟨c₀, hc₀_pos, hlower⟩, not_exists_inv_rate_of_pos_lower_bound hc₀_pos hlower⟩
  · rw [stochDiagOcpGrad_def]
    have htri := norm_add_le (gradient pseudoHuber (stochDiagOcpIter M k ω))
      (rademacherGradNoiseFin2 k ω)
    rw [norm_rademacherGradNoiseFin2] at htri
    linarith [norm_gradient_pseudoHuber_le_one (stochDiagOcpIter M k ω)]
  · simp_rw [norm_rademacherGradNoiseFin2, one_pow]; exact ⟨integrable_const 1, by simp⟩
  · have hx_past := measurable_stochDiagOcpIter_pastCoinsSigma M k
    have hhist_le := stochDiagOcpHistSigma_le_pastCoinsSigma M k
    have hζ_le : MeasurableSpace.comap (rademacherGradNoiseFin2 k) inferInstance ≤
        MeasurableSpace.comap (rademacherCoord k) inferInstance := by
      change MeasurableSpace.comap
        ((fun s : ℝ ↦ s • unitVec0Fin2) ∘ rademacherCoord k) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.smul_const unitVec0Fin2).comap_le
    have hε_le : MeasurableSpace.comap
        (fun _ : FairCoinSeq ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance ≤
        MeasurableSpace.comap (rademacherCoord k) inferInstance := by
      change MeasurableSpace.comap
        ((fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∘ rademacherCoord k) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_const.comap_le
    exact ⟨hx_past, hhist_le,
      condExp_rademacherCoord_smul_eq_zero hx_past.comap_le unitVec0Fin2,
      EventuallyEq.of_eq MeasureTheory.condExp_zero,
      ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k)
        hζ_le hhist_le,
      ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k)
        hε_le hhist_le⟩
  · have hmeas : Measurable (fun ω ↦ ‖gradient pseudoHuber (stochDiagOcpIter M k ω)‖ ^ 2) :=
      ((continuous_gradient_pseudoHuber.measurable.comp
        (measurable_stochDiagOcpIter M k)).norm).pow_const 2
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_gradient_pseudoHuber_le_one (stochDiagOcpIter M k ω),
        norm_nonneg (gradient pseudoHuber (stochDiagOcpIter M k ω))])

end StochasticCounterexample

/-! ### Deterministic period-`2` cycle disproof without curvature dominance -/

section DeterministicCounterexample

/-- Period-`2` initial vector `(\sqrt{5} / 2) e_0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def detPeriodTwoInit : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 5 / 2) • unitVec0Fin2

/-- Definitional expansion of `detPeriodTwoInit`. -/
theorem detPeriodTwoInit_def : detPeriodTwoInit = (Real.sqrt 5 / 2) • unitVec0Fin2 := rfl

/-- Squared Euclidean norm `‖detPeriodTwoInit‖ ^ 2 = 5 / 4`. -/
theorem norm_detPeriodTwoInit_sq : ‖detPeriodTwoInit‖ ^ 2 = 5 / 4 := by
  rw [detPeriodTwoInit_def, norm_smul, norm_unitVec0Fin2, mul_one, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Deterministic (`\zeta_k = 0`) Diag-OCP iterate trajectory on `scaledPseudoHuber3` with `M = I`,
`\beta_1 = \beta_2 = 0`, and `H_k = I`. -/
@[expose] noncomputable def detPeriodTwoIter (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (diagOcpFeedback (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 detPeriodTwoInit
    (fun _ y ↦ gradient scaledPseudoHuber3 y) (fun _ _ ↦ 1) k).1

/-- Definitional expansion of `detPeriodTwoIter`. -/
theorem detPeriodTwoIter_def (k : ℕ) :
    detPeriodTwoIter k = (diagOcpFeedback (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 detPeriodTwoInit
      (fun _ y ↦ gradient scaledPseudoHuber3 y) (fun _ _ ↦ 1) k).1 := rfl

private lemma gradient_scaledPseudoHuber3_sign_init {s : ℝ} (hs : s ^ 2 = 1) :
    gradient scaledPseudoHuber3 (s • detPeriodTwoInit) = (2 : ℝ) • (s • detPeriodTwoInit) := by
  have hnorm_sq : ‖s • detPeriodTwoInit‖ ^ 2 + 1 = (3 / 2 : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs, one_mul, norm_detPeriodTwoInit_sq]
    norm_num
  have hsqrt : Real.sqrt (‖s • detPeriodTwoInit‖ ^ 2 + 1) = 3 / 2 := by
    rw [hnorm_sq, Real.sqrt_sq (by norm_num)]
  rw [gradient_scaledPseudoHuber3, hsqrt, smul_smul]; norm_num

/-- Exact period-`2` oscillation `detPeriodTwoIter (k + 1) = (-1) ^ k • detPeriodTwoInit` for all
`k : ℕ`. -/
theorem detPeriodTwoIter_succ :
    ∀ k : ℕ, detPeriodTwoIter (k + 1) = (-1 : ℝ) ^ k • detPeriodTwoInit
  | 0 => by
    rw [detPeriodTwoIter_def, diagOcpFeedback_traj_eq, diagOcpTraj_one, pow_zero, one_smul]
  | k + 1 => by
    have ih := detPeriodTwoIter_succ k
    have htr := diagOcpFeedback_traj_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 detPeriodTwoInit
      (fun _ y ↦ gradient scaledPseudoHuber3 y) (fun _ _ ↦ 1)
    rw [detPeriodTwoIter_def, htr (k + 2), diagOcpTraj_succ_succ, ← htr (k + 1),
      ← detPeriodTwoIter_def, diagOcpSecondMomentHat_zero_decay _ (Nat.succ_pos k),
      diagOcpFirstMomentHat_zero_decay _ (Nat.succ_pos k), ← detPeriodTwoIter_def]
    have hnorm0 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * 1‖ < 1 := by simp
    have hgamma1 : diagOcpGamma (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (k + 1) = 1 := by
      rw [diagOcpGamma_def]; simp [zero_pow (Nat.succ_ne_zero (k + 1))]
    rw [diagOcpDir_eq_diagOcpGamma hnorm0, hgamma1, ih]
    have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul]; simp
    rw [gradient_scaledPseudoHuber3_sign_init hs]
    have hone_lin : ∀ v : EuclideanSpace ℝ (Fin 2),
        Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := fun v ↦
      PiLp.ext fun i ↦ by
        change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) i = _; rw [Matrix.one_mulVec]
    rw [hone_lin, pow_succ']; module

/-- Along `detPeriodTwoIter`, the squared gradient norm equals `5` at every step `k ≥ 1`. -/
theorem norm_gradient_scaledPseudoHuber3_detPeriodTwoIter_sq {k : ℕ} (hk : 1 ≤ k) :
    ‖gradient scaledPseudoHuber3 (detPeriodTwoIter k)‖ ^ 2 = 5 := by
  rcases k with _ | m; · omega
  have hs : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul]; simp
  rw [detPeriodTwoIter_succ m, gradient_scaledPseudoHuber3_sign_init hs, norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    hs, one_mul, norm_detPeriodTwoInit_sq]
  norm_num

/-- **Deterministic (`\zeta_k = 0`) period-`2` cycle disproof of unrepaired convergence**: on
`d = 2` with `f = scaledPseudoHuber3` (`L = 3`, `f^* = 3`), `M = I` (`\alpha = 1`),
`\beta_1 = \beta_2 = 0`, zero gradient and Hessian noise (`\zeta_k = 0`, `\varepsilon_k = 0`), and
`H_k = I` (`\mu = G_d = 1`), all five assumptions `(A1)`–`(A5)` hold on `fairCoinSeqMeasure`,
yet `x_{k+1} = (-1)^k x_{\mathrm{init}}` oscillates in a period-`2` cycle with
`\min_{1 \le k \le T} \mathbb{E}[\|\nabla f(x_k)\|^2] = 5` for every `T \ge 1`. -/
theorem disproof_unrepaired_convergence_deterministic_fin2 :
    let x := detPeriodTwoIter
    let g : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ gradient scaledPseudoHuber3 (x k)
    let ζ : ℕ → FairCoinSeq → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let ε : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
    let H : ℕ → FairCoinSeq → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let histSigma : ℕ → MeasurableSpace FairCoinSeq := fun k ↦
      ⨆ j ∈ Finset.Icc 1 (k - 1),
        (MeasurableSpace.comap (g j) inferInstance ⊔ MeasurableSpace.comap (H j) inferInstance)
    (Differentiable ℝ scaledPseudoHuber3 ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2),
        ‖gradient scaledPseudoHuber3 u - gradient scaledPseudoHuber3 v‖ ≤ 3 * ‖u - v‖) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 3 ≤ scaledPseudoHuber3 u)) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 2), ‖gradient scaledPseudoHuber3 u‖ ≤ 3) ∧
      (∀ k, 1 ≤ k → ∀ ω, ‖g k ω‖ ≤ 3) ∧
      (∀ k, 1 ≤ k →
        Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) fairCoinSeqMeasure ∧
          ∫ ω, ‖ζ k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1)) ∧
    (∀ k, 1 ≤ k →
      fairCoinSeqMeasure[ζ k | MeasurableSpace.comap (fun _ : FairCoinSeq ↦ x k) inferInstance]
        =ᵐ[fairCoinSeqMeasure] 0 ∧
      fairCoinSeqMeasure[ε k | MeasurableSpace.comap (fun _ : FairCoinSeq ↦ x k) inferInstance]
        =ᵐ[fairCoinSeqMeasure] 0 ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ζ k) inferInstance)
        (histSigma k) fairCoinSeqMeasure ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (ε k) inferInstance)
        (histSigma k) fairCoinSeqMeasure) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      (H k ω - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H k ω).PosSemidef) ∧
    (∀ k, 1 ≤ k → ∀ ω,
      ‖1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagOcpSecondMomentHat 0 (fun j ↦ H j ω) k‖ < 1) ∧
    (∀ k : ℕ, x (k + 1) = (-1 : ℝ) ^ k • detPeriodTwoInit) ∧
    (∀ k, 1 ≤ k → ‖gradient scaledPseudoHuber3 (x k)‖ ^ 2 = 5) ∧
    (∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ _ω, ‖gradient scaledPseudoHuber3 (x k)‖ ^ 2 ∂fairCoinSeqMeasure) = 5) ∧
    ¬ ∃ C : ℝ, ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ _ω, ‖gradient scaledPseudoHuber3 (x k)‖ ^ 2 ∂fairCoinSeqMeasure) ≤
          C / (T : ℝ) := by
  dsimp only
  have hexp5 : ∀ k, 1 ≤ k →
      (∫ _ω, ‖gradient scaledPseudoHuber3 (detPeriodTwoIter k)‖ ^ 2 ∂fairCoinSeqMeasure) = 5 := by
    intro k hk
    rw [norm_gradient_scaledPseudoHuber3_detPeriodTwoIter_sq hk, integral_const, probReal_univ,
      one_smul]
  have hinf5 : ∀ T : ℕ, (hT : 1 ≤ T) →
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ ∫ _ω, ‖gradient scaledPseudoHuber3 (detPeriodTwoIter k)‖ ^ 2
          ∂fairCoinSeqMeasure) = 5 := by
    intro T hT
    refine le_antisymm ?_ (Finset.le_inf' (Finset.nonempty_Icc.mpr hT) _
      fun k hk ↦ (hexp5 k (Finset.mem_Icc.mp hk).1).ge)
    exact (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).trans (hexp5 1 le_rfl).le
  refine ⟨⟨differentiable_scaledPseudoHuber3, lipschitz_gradient_scaledPseudoHuber3,
      three_le_scaledPseudoHuber3⟩,
    ⟨norm_gradient_scaledPseudoHuber3_le_three,
      fun _ _ _ ↦ norm_gradient_scaledPseudoHuber3_le_three _,
      fun _ _ ↦ ⟨by simp, by simp⟩⟩,
    fun k _ ↦ ?_,
    fun _ _ _ ↦ by simp [Matrix.PosSemidef.zero],
    fun k hk _ ↦ by rw [diagOcpSecondMomentHat_zero_decay _ hk]; simp,
    detPeriodTwoIter_succ,
    fun k hk ↦ norm_gradient_scaledPseudoHuber3_detPeriodTwoIter_sq hk,
    hinf5,
    not_exists_inv_rate_of_pos_lower_bound (by norm_num : (0 : ℝ) < 5)
      (fun k hk ↦ (hexp5 k hk).ge)⟩
  have hhist_past :
      (⨆ j ∈ Finset.Icc 1 (k - 1),
        (MeasurableSpace.comap
            (fun _ : FairCoinSeq ↦ gradient scaledPseudoHuber3 (detPeriodTwoIter j))
            inferInstance ⊔
          MeasurableSpace.comap
            (fun _ : FairCoinSeq ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance)) ≤
        pastCoinsSigma k :=
    iSup₂_le fun j _ ↦ sup_le
      (measurable_const : Measurable[pastCoinsSigma k] fun _ : FairCoinSeq ↦
        gradient scaledPseudoHuber3 (detPeriodTwoIter j)).comap_le
      (measurable_const : Measurable[pastCoinsSigma k] fun _ : FairCoinSeq ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).comap_le
  have hζ_le : MeasurableSpace.comap
      (fun _ : FairCoinSeq ↦ (0 : EuclideanSpace ℝ (Fin 2))) inferInstance ≤
      MeasurableSpace.comap (rademacherCoord k) inferInstance := by
    change MeasurableSpace.comap
      ((fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∘ rademacherCoord k) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_const.comap_le
  have hε_le : MeasurableSpace.comap
      (fun _ : FairCoinSeq ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance ≤
      MeasurableSpace.comap (rademacherCoord k) inferInstance := by
    change MeasurableSpace.comap
      ((fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∘ rademacherCoord k) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_const.comap_le
  exact ⟨EventuallyEq.of_eq MeasureTheory.condExp_zero,
    EventuallyEq.of_eq MeasureTheory.condExp_zero,
    ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k)
      hζ_le hhist_past,
    ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k)
      hε_le hhist_past⟩

end DeterministicCounterexample

end Papers.arxiv_2511_04232

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_03694.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.BernoulliDesign
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2406_03694.Estimates
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Concentration Inequalities for DIP-SCI Recovery

Chi-squared, Bernoulli mask Hoeffding, and conditionally Gaussian inner-product tail inequalities
used in the noiseless and noisy DIP-SCI recovery proofs of `arXiv:2406.03694v1`.

## Main declarations

* `chiSquaredMeasure_tail_le_exp`, `chiSquared_tail`: sharp Chernoff upper tail bound for sums of
  $n$ i.i.d. $\mathcal{N}(0, 1)^2$ random variables.
* `gaussianNoise_norm_sq_tail_lt`: strict tail bound
  $\mathbb{P}(\|\mathbf{z}\|_2^2 > 3 n \sigma_z^2) < e^{-0.3 n}$ using $\varepsilon_{z3} = 2$.
* `sciForward_norm_sq_integral_eq`: exact expectation formula for $\|\mathbf{H}\mathbf{u}\|_2^2$
  under i.i.d. $\mathrm{Bernoulli}(p)$ masks.
* `sciForward_norm_sq_upper_tail_lt`, `sciForward_norm_sq_lower_tail_lt`: strict Hoeffding upper
  and lower concentration bounds for $\|\mathbf{H}\mathbf{u}\|_2^2 / n$.
* `gaussianNoise_inner_tail`, `gaussianNoise_inner_tail_sci`: Gaussian linear-form tail bound
  conditioned on the random binary mask $\mathbf{D}$.

## Source correspondence

Corresponds to `main.tex`:

* Section 6.1 (Lemma 6.1): `chiSquaredMeasure_tail_le_exp`, `chiSquared_tail`.
* Section 6.2 (expectation identity and Hoeffding tail bounds in the proof of Theorem 3.1):
  `sciForward_norm_sq_integral_eq`, `sciForward_norm_sq_upper_tail_lt`,
  `sciForward_norm_sq_lower_tail_lt`.
* Section 6.4 (Gaussian linear-form and chi-squared noise tail events in the proof of Theorem 3.4):
  `gaussianNoise_inner_tail`, `gaussianNoise_inner_tail_sci`, `gaussianNoise_norm_sq_tail_lt`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2406_03694

/-! ### 1. Chi-Squared Concentration -/

section ChiSquaredTail

private lemma integrable_exp_mul_id_chiSquaredMeasure {k t : ℝ} (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (TauCeti.Probability.chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | hk_pos
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 0) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      trivial
    simpa [integrableExpSet] using hmem
  · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos, mem_Iio]
      rwa [one_div]
    simpa [integrableExpSet] using hmem

/-- Sharp Chernoff upper tail bound on `chiSquaredMeasure (n : ℝ)`:
`P(x ≥ n (1 + t)) ≤ exp (-(n / 2) (t - ln (1 + t)))` for all `0 ≤ t`. -/
theorem chiSquaredMeasure_tail_le_exp {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real {x : ℝ | (n : ℝ) * (1 + t) ≤ x} ≤
      Real.exp (-(n : ℝ) / 2 * (t - Real.log (1 + t))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  let s : ℝ := t / (2 * (1 + t))
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs_half : s < 2⁻¹ := by
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h12s : 1 - 2 * s = (1 + t)⁻¹ := by
    dsimp [s]
    field_simp
    ring
  have hchernoff := measure_ge_le_exp_mul_mgf
    (μ := TauCeti.Probability.chiSquaredMeasure (n : ℝ)) (X := id)
    ((n : ℝ) * (1 + t)) hs0
    (integrable_exp_mul_id_chiSquaredMeasure (Nat.cast_nonneg n) hs_half)
  refine hchernoff.trans ?_
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg n) hs_half, h12s,
    Real.inv_rpow h1t.le, Real.rpow_neg h1t.le, inv_inv, Real.rpow_def_of_pos h1t, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  dsimp [s]
  field_simp
  ring

/-- Chi-squared upper tail concentration: if `Z₁, ..., Zₙ` are i.i.d. standard normal random
variables, then for any `t ≥ 0`,
`P(∑ i, (Z i)^2 ≥ n (1 + t)) ≤ exp (-(n / 2) (t - ln (1 + t)))`. -/
theorem chiSquared_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z μ)
    (hlaw : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (n : ℝ) * (1 + t) ≤ ∑ i : Fin n, (Z i ω) ^ 2} ≤
      Real.exp (-(n : ℝ) / 2 * (t - Real.log (1 + t))) := by
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
  simp only [Fintype.card_fin] at hsum_law
  have hmeas : MeasurableSet {x : ℝ | (n : ℝ) * (1 + t) ≤ x} := measurableSet_Ici
  have hpre : μ.real {ω | (n : ℝ) * (1 + t) ≤ ∑ i : Fin n, (Z i ω) ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).real
        {x : ℝ | (n : ℝ) * (1 + t) ≤ x} := by
    rw [measureReal_def, measureReal_def, ← hsum_law.measure_eq hmeas]
  rw [hpre]
  exact chiSquaredMeasure_tail_le_exp ht

private lemma two_sub_log_three_div_two_gt : (0.3 : ℝ) < (2 - Real.log 3) / 2 := by
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (Real.exp (7 / 5 : ℝ)) ^ (5 : ℕ) := by
    have hexp7 : (Real.exp (7 / 5 : ℝ)) ^ (5 : ℕ) = (Real.exp 1) ^ (7 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [hexp7]
    calc (3 : ℝ) ^ (5 : ℕ) < (5 / 2 : ℝ) ^ (7 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (7 : ℕ) := pow_lt_pow_left₀ hexp1 (by norm_num) (by positivity)
  have h3_lt : (3 : ℝ) < Real.exp (7 / 5 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
  have hlog3 : Real.log 3 < 7 / 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3_lt
  linarith

/-- Strict chi-squared noise norm bound with `ε_{z3} = 2`: for `1 ≤ n`, `0 ≤ σ_z`, and
independent `Z j ~ N(0, σ_z^2)`, `P(‖Z‖^2 > 3 n σ_z^2) < exp (-0.3 n)`. -/
theorem gaussianNoise_norm_sq_tail_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ} {σ_z : ℝ} (hσ : 0 ≤ σ_z)
    (hindep : iIndepFun Z μ)
    (hlaw : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ) :
    μ.real {ω | (n : ℝ) * σ_z ^ 2 * (1 + 2) < ∑ j : Fin n, (Z j ω) ^ 2} <
      Real.exp (-0.3 * (n : ℝ)) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  rcases hσ.eq_or_lt' with rfl | hσ_pos
  · have hzero : ∀ j : Fin n, Z j =ᵐ[μ] 0 := by
      intro j
      have h0 : Real.toNNReal ((0 : ℝ) ^ 2) = 0 := by simp
      have hsub0 : HasSubgaussianMGF (Z j) 0 μ :=
        hasSubgaussianMGF_of_hasLaw_gaussianReal_zero (h0 ▸ hlaw j)
      exact hsub0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hall : ∀ᵐ ω ∂μ, ∀ j : Fin n, Z j ω = 0 := ae_all_iff.mpr hzero
    have hnull : μ {ω | (n : ℝ) * (0 : ℝ) ^ 2 * (1 + 2) < ∑ j : Fin n, (Z j ω) ^ 2} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        (hall.mono fun ω hω hlt ↦ by simp [hω] at hlt)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact Real.exp_pos _
  · let Z₀ : Fin n → Ω → ℝ := fun j ω ↦ σ_z⁻¹ * Z j ω
    have hm : Measurable (fun x : ℝ ↦ σ_z⁻¹ * x) := measurable_const.mul measurable_id
    have hZ₀_indep : iIndepFun Z₀ μ :=
      hindep.comp (fun _ x ↦ σ_z⁻¹ * x) (fun _ ↦ hm)
    have hZ₀_law : ∀ j : Fin n, HasLaw (Z₀ j) (gaussianReal 0 1) μ := by
      intro j
      have hmap : (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))).map (fun x : ℝ ↦ σ_z⁻¹ * x) =
          gaussianReal 0 1 := by
        rw [show (fun x : ℝ ↦ σ_z⁻¹ * x) = (σ_z⁻¹ * ·) from rfl, gaussianReal_map_const_mul]
        congr 1
        · simp
        · ext
          simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
            Real.coe_toNNReal _ (sq_nonneg σ_z)]
          field_simp [hσ_pos.ne']
      have hlaw_map : HasLaw (fun x : ℝ ↦ σ_z⁻¹ * x) (gaussianReal 0 1)
          (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) :=
        ⟨hm.aemeasurable, hmap⟩
      exact hlaw_map.comp (hlaw j)
    have hsub : {ω | (n : ℝ) * σ_z ^ 2 * (1 + 2) < ∑ j : Fin n, (Z j ω) ^ 2} ⊆
        {ω | (n : ℝ) * (1 + 2) ≤ ∑ j : Fin n, (Z₀ j ω) ^ 2} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hfac : ∑ j : Fin n, (Z₀ j ω) ^ 2 =
          (σ_z ^ 2)⁻¹ * ∑ j : Fin n, (Z j ω) ^ 2 := by
        simp only [Z₀, mul_pow, inv_pow, ← Finset.mul_sum]
      rw [hfac]
      have hdiv := (lt_inv_mul_iff₀ (sq_pos_of_pos hσ_pos)).mpr (by linarith :
        σ_z ^ 2 * ((n : ℝ) * (1 + 2)) < ∑ j : Fin n, (Z j ω) ^ 2)
      exact hdiv.le
    have htail := chiSquared_tail hZ₀_indep hZ₀_law (t := 2) (by norm_num)
    have hmono := measureReal_mono (μ := μ) hsub
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp_lt : Real.exp (-(n : ℝ) / 2 * (2 - Real.log (1 + 2))) <
        Real.exp (-0.3 * (n : ℝ)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hgt := two_sub_log_three_div_two_gt
      norm_num only
      nlinarith
    exact (hmono.trans htail).trans_lt hexp_lt

end ChiSquaredTail

/-! ### 2. Strict Sub-Gaussian Chernoff Tail and Bernoulli Mask Hoeffding Bounds -/

section BernoulliMaskConcentration

private lemma hasSubgaussianMGF_measure_ge_lt_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hsub : HasSubgaussianMGF X c μ) (hmean : μ[X] = 0)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ X ω} < Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
  · have hc_eq : c = 0 := NNReal.eq hc0.symm
    subst hc_eq
    have hae : X =ᵐ[μ] 0 := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hnull : μ {ω | ε ≤ X ω} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun ω hω hge ↦ by simp [hω] at hge; linarith)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact Real.exp_pos _
  · let t : ℝ := ε / (c : ℝ)
    have ht_pos : 0 < t := div_pos hε hc_pos
    let X' : Ω → ℝ := hsub.aemeasurable.mk X
    have hX'_meas : Measurable X' := hsub.aemeasurable.measurable_mk
    have hX_ae : X =ᵐ[μ] X' := hsub.aemeasurable.ae_eq_mk
    let A : Set Ω := {ω | ε ≤ X ω}
    let A' : Set Ω := {ω | ε ≤ X' ω}
    have hA'_meas : MeasurableSet A' := measurableSet_le measurable_const hX'_meas
    have hAA' : A =ᵐ[μ] A' := by
      filter_upwards [hX_ae] with ω hω
      simp [A, A', hω]
    have hA_eq : μ.real A = μ.real A' := measureReal_congr hAA'
    have hX'_int : Integrable X' μ := hsub.integrable.congr hX_ae
    have hmean' : μ[X'] = 0 := (integral_congr_ae hX_ae).symm.trans hmean
    have hAc_pos : 0 < μ A'ᶜ := by
      by_contra h0
      have h0' : μ A'ᶜ = 0 := le_antisymm (not_lt.mp h0) bot_le
      have hae_ge : ∀ᵐ ω ∂μ, ε ≤ X' ω := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0'] with ω hω
        simpa [A'] using hω
      have hint_ge : μ[fun _ : Ω ↦ ε] ≤ μ[X'] :=
        integral_mono_ae (integrable_const ε) hX'_int hae_ge
      rw [integral_const, probReal_univ, one_smul, hmean'] at hint_ge
      linarith
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * X' ω)) μ := by
      refine (hsub.integrable_exp_mul t).congr ?_
      filter_upwards [hX_ae] with ω hω
      simp [hω]
    have hsplit : ∫ ω, Real.exp (t * X' ω) ∂μ =
        (∫ ω in A', Real.exp (t * X' ω) ∂μ) + (∫ ω in A'ᶜ, Real.exp (t * X' ω) ∂μ) :=
      (integral_add_compl hA'_meas hexp_int).symm
    have hleft : Real.exp (t * ε) * μ.real A' ≤ ∫ ω in A', Real.exp (t * X' ω) ∂μ := by
      have hconst : ∫ _ in A', Real.exp (t * ε) ∂μ = Real.exp (t * ε) * μ.real A' := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_lt_top μ A').ne)
        hexp_int.integrableOn hA'_meas fun ω hω ↦ ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_pos.le)
    have hright : 0 < ∫ ω in A'ᶜ, Real.exp (t * X' ω) ∂μ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hexp_int.integrableOn).mpr ?_
      have hsupp : Function.support (fun ω ↦ Real.exp (t * X' ω)) = Set.univ := by
        ext ω
        simp [(Real.exp_pos _).ne']
      simpa [hsupp] using hAc_pos
    have hmgf_lt : Real.exp (t * ε) * μ.real A' < mgf X μ t := by
      have hmgf_eq : mgf X μ t = ∫ ω, Real.exp (t * X' ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hX_ae] with ω hω
        simp [hω]
      rw [hmgf_eq, hsplit]
      linarith
    have hmgf_le : mgf X μ t ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := hsub.mgf_le t
    have hbound : Real.exp (t * ε) * μ.real A' < Real.exp ((c : ℝ) * t ^ 2 / 2) :=
      lt_of_lt_of_le hmgf_lt hmgf_le
    rw [hA_eq]
    have hdiv := (lt_div_iff₀' (Real.exp_pos (t * ε))).mpr hbound
    refine lt_of_lt_of_eq hdiv ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp [t]
    field_simp [hc_pos.ne']
    ring

/-- Expected squared norm of `sciForward D u` under independent `Bernoulli(p)` mask entries:
`E[‖H u‖²] = p^2 ‖∑ i, u_i‖² + (p - p^2) ‖u‖²`. -/
theorem sciForward_norm_sq_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    ∫ ω, ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 ∂μ =
      (p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2 := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hD_ae01 : ∀ i j, ∀ᵐ ω ∂μ, D i j ω = 0 ∨ D i j ω = 1 := fun i j ↦
    ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hD_law i j)
  have hD_mean : ∀ i j, ∫ ω, D i j ω ∂μ = (p : ℝ) := fun i j ↦ by
    simpa using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hD_law i j)
  have hD_prod_int : ∀ i₁ i₂ j, Integrable (fun ω ↦ D i₁ j ω * D i₂ j ω) μ := by
    intro i₁ i₂ j
    refine Integrable.of_mem_Icc (0 : ℝ) 1
      (((hD_law i₁ j).aemeasurable.mul (hD_law i₂ j).aemeasurable)) ?_
    filter_upwards [hD_ae01 i₁ j, hD_ae01 i₂ j] with ω h1 h2
    rcases h1 with h10 | h10 <;> rcases h2 with h20 | h20 <;> simp [h10, h20]
  have hD_prod_mean : ∀ i₁ i₂ j,
      ∫ ω, D i₁ j ω * D i₂ j ω ∂μ = if i₁ = i₂ then (p : ℝ) else (p : ℝ) ^ 2 := by
    intro i₁ i₂ j
    by_cases h : i₁ = i₂
    · subst h
      simp only [ite_true]
      have hae_sq : (fun ω ↦ D i₁ j ω * D i₁ j ω) =ᵐ[μ] D i₁ j := by
        filter_upwards [hD_ae01 i₁ j] with ω hω
        rcases hω with h0 | h0 <;> simp [h0]
      rw [integral_congr_ae hae_sq, hD_mean i₁ j]
    · simp only [h, ↓reduceIte]
      have hind : IndepFun (D i₁ j) (D i₂ j) μ :=
        hD_indep.indepFun (show (i₁, j) ≠ (i₂, j) from fun heq ↦ h (Prod.mk.inj heq).1)
      have hmul := hind.integral_mul_eq_mul_integral
        (hD_law i₁ j).aemeasurable.aestronglyMeasurable
        (hD_law i₂ j).aemeasurable.aestronglyMeasurable
      change ∫ ω, D i₁ j ω * D i₂ j ω ∂μ = (∫ ω, D i₁ j ω ∂μ) * (∫ ω, D i₂ j ω ∂μ) at hmul
      rw [hmul, hD_mean i₁ j, hD_mean i₂ j, sq]
  have hU_eq : ∀ ω, ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 =
      ∑ j : Fin n, ∑ i₁ : Fin B, ∑ i₂ : Fin B,
        (u (i₁, j) * u (i₂, j)) * (D i₁ j ω * D i₂ j ω) := by
    intro ω
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sciForward_apply, Real.norm_eq_abs, sq_abs]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  simp_rw [hU_eq]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₂ _ ↦ (hD_prod_int i₁ i₂ j).const_mul _]
  have hterm : ∀ j : Fin n,
      (∫ ω, ∑ i₁ : Fin B, ∑ i₂ : Fin B, (u (i₁, j) * u (i₂, j)) * (D i₁ j ω * D i₂ j ω) ∂μ) =
        (p : ℝ) ^ 2 * (∑ i : Fin B, u (i, j)) ^ 2 +
          ((p : ℝ) - (p : ℝ) ^ 2) * ∑ i : Fin B, (u (i, j)) ^ 2 := by
    intro j
    rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      (hD_prod_int i₁ i₂ j).const_mul _]
    have hsplit : ∀ i₁ : Fin B,
        (∫ ω, ∑ i₂ : Fin B, (u (i₁, j) * u (i₂, j)) * (D i₁ j ω * D i₂ j ω) ∂μ) =
          ∑ i₂ : Fin B, (u (i₁, j) * u (i₂, j)) *
            (if i₁ = i₂ then (p : ℝ) else (p : ℝ) ^ 2) := by
      intro i₁
      rw [integral_finsetSum _ fun i₂ _ ↦ (hD_prod_int i₁ i₂ j).const_mul _]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [integral_const_mul, hD_prod_mean i₁ i₂ j]
    simp_rw [hsplit]
    have hrewrite : (∑ i₁ : Fin B, ∑ i₂ : Fin B,
        (u (i₁, j) * u (i₂, j)) * (if i₁ = i₂ then (p : ℝ) else (p : ℝ) ^ 2)) =
        (∑ i₁ : Fin B, ∑ i₂ : Fin B, (p : ℝ) ^ 2 * (u (i₁, j) * u (i₂, j))) +
          ∑ i : Fin B, ((p : ℝ) - (p : ℝ) ^ 2) * (u (i, j)) ^ 2 := by
      have hsub : ∀ i₁ : Fin B,
          (∑ i₂ : Fin B, (u (i₁, j) * u (i₂, j)) * (if i₁ = i₂ then (p : ℝ) else (p : ℝ) ^ 2)) =
            (∑ i₂ : Fin B, (p : ℝ) ^ 2 * (u (i₁, j) * u (i₂, j))) +
              ((p : ℝ) - (p : ℝ) ^ 2) * (u (i₁, j)) ^ 2 := by
        intro i₁
        have hif : ∀ i₂ : Fin B,
            (u (i₁, j) * u (i₂, j)) * (if i₁ = i₂ then (p : ℝ) else (p : ℝ) ^ 2) =
              (p : ℝ) ^ 2 * (u (i₁, j) * u (i₂, j)) +
                if i₁ = i₂ then ((p : ℝ) - (p : ℝ) ^ 2) * (u (i₁, j)) ^ 2 else 0 := by
          intro i₂
          by_cases h : i₁ = i₂
          · subst h
            simp only [ite_true]
            ring
          · simp only [h, ↓reduceIte, add_zero]
            ring
        simp_rw [hif, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hsub, Finset.sum_add_distrib]
    rw [hrewrite, ← Finset.mul_sum]
    congr 1
    · have hsum_sq : (∑ i : Fin B, u (i, j)) ^ 2 =
          ∑ i₁ : Fin B, ∑ i₂ : Fin B, u (i₁, j) * u (i₂, j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.mul_sum _ _ _
      rw [hsum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_eval : ∀ j : Fin n,
      (∑ i : Fin B, (cubeVecEquiv B n).symm u i) j = ∑ i : Fin B, u (i, j) := by
    intro j
    have hs : ∀ s : Finset (Fin B),
        (∑ i ∈ s, (cubeVecEquiv B n).symm u i) j = ∑ i ∈ s, u (i, j) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hs Finset.univ
  have hsum_norm : ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 =
      ∑ j : Fin n, (∑ i : Fin B, u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hsum_eval j, Real.norm_eq_abs, sq_abs]
  have hu_norm : ‖u‖ ^ 2 = ∑ j : Fin n, ∑ i : Fin B, (u (i, j)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hsum_norm, hu_norm]

private lemma sciForward_pixel_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    iIndepFun (fun (j : Fin n) ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2) μ := by
  let D_col : Fin n → Fin B → Ω → ℝ := fun j i ω ↦ D i j ω
  have hD_col_indep : iIndepFun (Function.uncurry D_col) μ := by
    have hpre := hD_indep.precomp (Prod.swap_injective : Function.Injective (Prod.swap :
      Fin n × Fin B → Fin B × Fin n))
    exact hpre
  have hrow_indep := iIndepFun_row_of_entrywise hD_col_indep
    (fun j i ↦ (hD_law i j).aemeasurable)
  exact hrow_indep.comp (fun j row ↦ (∑ i : Fin B, row i * u (i, j)) ^ 2)
    (fun j ↦ by fun_prop)

private lemma sciForward_pixel_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval} [IsProbabilityMeasure μ]
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i j, |u (i, j)| ≤ r) (j : Fin n) :
    HasSubgaussianMGF (fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2 -
        μ[fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2])
      ((‖(B : ℝ) ^ 2 * r ^ 2 - 0‖₊ / 2) ^ 2) μ := by
  have hmeas : AEMeasurable (fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2) μ :=
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hD_law i j).aemeasurable.mul_const _) |>.pow_const 2
  have hae : ∀ᵐ ω ∂μ, ∀ i : Fin B, D i j ω = 0 ∨ D i j ω = 1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hD_law i j)
  refine hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := (B : ℝ) ^ 2 * r ^ 2) hmeas ?_
  filter_upwards [hae] with ω hω
  refine ⟨sq_nonneg _, ?_⟩
  have hsum_abs : |∑ i : Fin B, D i j ω * u (i, j)| ≤ (B : ℝ) * r := by
    calc |∑ i : Fin B, D i j ω * u (i, j)|
        ≤ ∑ i : Fin B, |D i j ω * u (i, j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin B, r := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          rcases hω i with h0 | h1
          · simpa [h0] using hr
          · simpa [h1] using hu i j
      _ = (B : ℝ) * r := by simp
  calc (∑ i : Fin B, D i j ω * u (i, j)) ^ 2
      = |∑ i : Fin B, D i j ω * u (i, j)| ^ 2 := (sq_abs _).symm
    _ ≤ ((B : ℝ) * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    _ = (B : ℝ) ^ 2 * r ^ 2 := by ring

private lemma sciForward_pixel_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval} [IsProbabilityMeasure μ]
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) (j : Fin n) :
    Integrable (fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2) μ := by
  have hae : ∀ᵐ ω ∂μ, ∀ i : Fin B, D i j ω = 0 ∨ D i j ω = 1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hD_law i j)
  let r : ℝ := ∑ i : Fin B, |u (i, j)|
  have hr : ∀ᵐ ω ∂μ, (∑ i : Fin B, D i j ω * u (i, j)) ^ 2 ∈ Set.Icc (0 : ℝ) (r ^ 2) := by
    filter_upwards [hae] with ω hω
    refine ⟨sq_nonneg _, ?_⟩
    have hsum : |∑ i : Fin B, D i j ω * u (i, j)| ≤ r := by
      calc |∑ i : Fin B, D i j ω * u (i, j)|
          ≤ ∑ i : Fin B, |D i j ω * u (i, j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin B, |u (i, j)| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            rcases hω i with h0 | h0 <;> simp [h0]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum 2)
  exact Integrable.of_mem_Icc 0 (r ^ 2)
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hD_law i j).aemeasurable.mul_const _).pow_const 2) hr

private lemma sciForward_pixel_sum_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    (∑ j : Fin n, μ[fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2]) =
      (p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2 := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  have hsum_int : ∑ j : Fin n, μ[fun ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2] =
      ∫ ω, ∑ j : Fin n, (∑ i : Fin B, D i j ω * u (i, j)) ^ 2 ∂μ :=
    (integral_finsetSum Finset.univ fun j _ ↦ sciForward_pixel_integrable hD_law u j).symm
  have hnorm_eq : ∀ ω, ∑ j : Fin n, (∑ i : Fin B, D i j ω * u (i, j)) ^ 2 =
      ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sciForward_apply, Real.norm_eq_abs]
  simp_rw [hnorm_eq] at hsum_int
  rw [hsum_int]
  exact sciForward_norm_sq_integral_eq hD_indep hD_law u

/-- Strict Hoeffding upper tail bound for `‖sciForward D u‖ ^ 2 / n`:
for `1 ≤ B`, `1 ≤ n`, `0 < ε`, and `|u (i, j)| ≤ r`,
`P((1/n) ‖H u‖² > E[(1/n) ‖H u‖²] + B r² ε) < exp (-2 n ε² / B²)`. -/
theorem sciForward_norm_sq_upper_tail_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (hu : ∀ i j, |u (i, j)| ≤ r) :
    μ.real {ω | ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * r ^ 2 * ε <
        (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2} <
      Real.exp (-2 * (n : ℝ) * ε ^ 2 / (B : ℝ) ^ 2) := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  rcases hr.eq_or_lt' with rfl | hr_pos
  · have hu0 : u = 0 := by
      ext ⟨i, j⟩
      exact abs_nonpos_iff.mp (hu i j)
    have hbot : {ω | ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
        (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * (0 : ℝ) ^ 2 * ε <
        (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2} = ∅ := by
      ext ω
      simp [hu0, show sciForward (fun i j ↦ D i j ω) 0 = 0 from by ext j; simp]
    rw [hbot, measureReal_empty]
    exact Real.exp_pos _
  · let U : Fin n → Ω → ℝ := fun j ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2
    let shift : Fin n → ℝ → ℝ := fun j x ↦ x - μ[U j]
    let X : Fin n → Ω → ℝ := fun j ω ↦ shift j (U j ω)
    let c : ℝ≥0 := (‖(B : ℝ) ^ 2 * r ^ 2 - 0‖₊ / 2) ^ 2
    have hc_val : (c : ℝ) = (B : ℝ) ^ 4 * r ^ 4 / 4 := by
      have hnn : 0 ≤ (B : ℝ) ^ 2 * r ^ 2 := by positivity
      dsimp [c]
      rw [sub_zero, abs_of_nonneg hnn]
      ring
    have hX_indep : iIndepFun X μ :=
      (sciForward_pixel_iIndepFun hD_indep hD_law u).comp shift
        (fun _ ↦ measurable_id.sub measurable_const)
    have hX_sub : ∀ j : Fin n, HasSubgaussianMGF (X j) c μ :=
      sciForward_pixel_hasSubgaussianMGF hD_law u hr hu
    have hsum_sub : HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, X j ω)
        (∑ _j : Fin n, c) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun hX_indep (fun j _ ↦ hX_sub j)
    have hsum_mean : μ[fun ω ↦ ∑ j : Fin n, X j ω] = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hX_sub j).integrable]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hUint : Integrable (U j) μ := sciForward_pixel_integrable hD_law u j
      simp [X, shift, integral_sub hUint (integrable_const _)]
    let δ : ℝ := (n : ℝ) * (B : ℝ) * r ^ 2 * ε
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hsub_set :
        {ω | ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
            (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * r ^ 2 * ε <
            (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2} ⊆
        {ω | δ ≤ ∑ j : Fin n, X j ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hmul_n := mul_lt_mul_of_pos_left hω hn_pos
      have hnorm : ∑ j : Fin n, U j ω = ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [U, sciForward_apply, Real.norm_eq_abs]
      have hexp := sciForward_pixel_sum_expectation hD_indep hD_law u
      have hsum_eq : ∑ j : Fin n, X j ω =
          ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 -
            ((p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
              ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2) := by
        simp only [X, shift, Finset.sum_sub_distrib, hnorm, ← hexp]
        rfl
      rw [hsum_eq]
      have hleft_eq : (n : ℝ) * (((p : ℝ) ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
          (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 + (B : ℝ) * r ^ 2 * ε) =
          ((p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
            ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2) + δ := by
        dsimp [δ]
        field_simp [hn_pos.ne']
      have hright_eq : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2) =
          ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    have hlt := hasSubgaussianMGF_measure_ge_lt_of_integral_eq_zero hsum_sub hsum_mean hδ_pos
    refine (measureReal_mono hsub_set).trans_lt (lt_of_lt_of_eq hlt ?_)
    congr 1
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_val]
    dsimp [δ]
    field_simp [hB_pos.ne', hn_pos.ne', hr_pos.ne']
    ring

/-- Strict Hoeffding lower tail bound for `‖sciForward D u‖ ^ 2 / n`:
for `1 ≤ B`, `1 ≤ n`, `0 < ε`, and `|u (i, j)| ≤ r`,
`P((1/n) ‖H u‖² < E[(1/n) ‖H u‖²] - B r² ε) < exp (-2 n ε² / B²)`. -/
theorem sciForward_norm_sq_lower_tail_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) {D : Fin B → Fin n → Ω → ℝ} {p : unitInterval}
    (hD_indep : iIndepFun (Function.uncurry D) μ)
    (hD_law : ∀ i j, HasLaw (D i j) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (hu : ∀ i j, |u (i, j)| ≤ r) :
    μ.real {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 <
        ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
          (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 - (B : ℝ) * r ^ 2 * ε} <
      Real.exp (-2 * (n : ℝ) * ε ^ 2 / (B : ℝ) ^ 2) := by
  have : IsProbabilityMeasure μ := hD_indep.isProbabilityMeasure
  rcases hr.eq_or_lt' with rfl | hr_pos
  · have hu0 : u = 0 := by
      ext ⟨i, j⟩
      exact abs_nonpos_iff.mp (hu i j)
    have hbot : {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 <
        ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
          (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 - (B : ℝ) * (0 : ℝ) ^ 2 * ε} = ∅ := by
      ext ω
      simp [hu0, show sciForward (fun i j ↦ D i j ω) 0 = 0 from by ext j; simp]
    rw [hbot, measureReal_empty]
    exact Real.exp_pos _
  · let U : Fin n → Ω → ℝ := fun j ω ↦ (∑ i : Fin B, D i j ω * u (i, j)) ^ 2
    let shift : Fin n → ℝ → ℝ := fun j x ↦ μ[U j] - x
    let X : Fin n → Ω → ℝ := fun j ω ↦ shift j (U j ω)
    let c : ℝ≥0 := (‖(B : ℝ) ^ 2 * r ^ 2 - 0‖₊ / 2) ^ 2
    have hc_val : (c : ℝ) = (B : ℝ) ^ 4 * r ^ 4 / 4 := by
      have hnn : 0 ≤ (B : ℝ) ^ 2 * r ^ 2 := by positivity
      dsimp [c]
      rw [sub_zero, abs_of_nonneg hnn]
      ring
    have hX_indep : iIndepFun X μ :=
      (sciForward_pixel_iIndepFun hD_indep hD_law u).comp shift
        (fun _ ↦ measurable_const.sub measurable_id)
    have hX_sub : ∀ j : Fin n, HasSubgaussianMGF (X j) c μ := fun j ↦ by
      have hsub := (sciForward_pixel_hasSubgaussianMGF hD_law u hr hu j).neg
      refine hsub.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [X, shift, U, Pi.neg_apply]
      ring
    have hsum_sub : HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, X j ω)
        (∑ _j : Fin n, c) μ :=
      HasSubgaussianMGF.sum_of_iIndepFun hX_indep (fun j _ ↦ hX_sub j)
    have hsum_mean : μ[fun ω ↦ ∑ j : Fin n, X j ω] = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hX_sub j).integrable]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hUint : Integrable (U j) μ := sciForward_pixel_integrable hD_law u j
      simp [X, shift, integral_sub (integrable_const _) hUint]
    let δ : ℝ := (n : ℝ) * (B : ℝ) * r ^ 2 * ε
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hsub_set :
        {ω | (1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 <
            ((p : ℝ) ^ 2 / n) * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
              (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 - (B : ℝ) * r ^ 2 * ε} ⊆
        {ω | δ ≤ ∑ j : Fin n, X j ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hmul_n := mul_lt_mul_of_pos_left hω hn_pos
      have hnorm : ∑ j : Fin n, U j ω = ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [U, sciForward_apply, Real.norm_eq_abs]
      have hexp := sciForward_pixel_sum_expectation hD_indep hD_law u
      have hsum_eq : ∑ j : Fin n, X j ω =
          ((p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
              ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2) -
            ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := by
        simp only [X, shift, Finset.sum_sub_distrib, hnorm, ← hexp]
        rfl
      rw [hsum_eq]
      have hleft_eq : (n : ℝ) * ((1 / (n : ℝ)) * ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2) =
          ‖sciForward (fun i j ↦ D i j ω) u‖ ^ 2 := by
        field_simp [hn_pos.ne']
      have hright_eq : (n : ℝ) * (((p : ℝ) ^ 2 / n) *
          ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
          (((p : ℝ) - (p : ℝ) ^ 2) / n) * ‖u‖ ^ 2 - (B : ℝ) * r ^ 2 * ε) =
          ((p : ℝ) ^ 2 * ‖∑ i : Fin B, (cubeVecEquiv B n).symm u i‖ ^ 2 +
            ((p : ℝ) - (p : ℝ) ^ 2) * ‖u‖ ^ 2) - δ := by
        dsimp [δ]
        field_simp [hn_pos.ne']
      linarith
    have hlt := hasSubgaussianMGF_measure_ge_lt_of_integral_eq_zero hsum_sub hsum_mean hδ_pos
    refine (measureReal_mono hsub_set).trans_lt (lt_of_lt_of_eq hlt ?_)
    congr 1
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc_val]
    dsimp [δ]
    field_simp [hB_pos.ne', hn_pos.ne', hr_pos.ne']
    ring

end BernoulliMaskConcentration

/-! ### 3. Conditional Gaussian Linear-Form Concentration -/

section ConditionalGaussianConcentration

private def boolMaskToReal {B n : ℕ} (d : Fin B → Fin n → Bool) (i : Fin B) (j : Fin n) : ℝ :=
  if d i j then 1 else 0

private lemma boolMaskToReal_injective (B n : ℕ) :
    Function.Injective (boolMaskToReal (B := B) (n := n)) := by
  intro d₁ d₂ h
  ext i j
  have hij := congrFun (congrFun h i) j
  by_cases h1 : d₁ i j <;> by_cases h2 : d₂ i j <;> simp [boolMaskToReal, h1, h2] at hij ⊢

/-- Conditioned on a binary random mask `D` independent of i.i.d. centered Gaussian noise
`Z ~ N(0, σ_z^2 I_n)`, `P(|⟨z, H u⟩| > ε √(2 n) σ_z ‖H u‖) ≤ 2 exp (-n ε²)`. -/
theorem gaussianNoise_inner_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ} {σ_z ε : ℝ}
    (hσ : 0 ≤ σ_z) (hε : 0 ≤ ε)
    (hD_meas : ∀ i j, AEMeasurable (D i j) μ)
    (hD_bin : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = 0 ∨ D i j ω = 1)
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    μ.real {ω | ε * √(2 * (n : ℝ)) * σ_z * ‖sciForward (fun i j ↦ D i j ω) u‖ <
        |⟪WithLp.toLp 2 (fun j ↦ Z j ω), sciForward (fun i j ↦ D i j ω) u⟫|} ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  let D' : Fin B → Fin n → Ω → ℝ := fun i j ↦ (hD_meas i j).mk (D i j)
  let Z' : Fin n → Ω → ℝ := fun j ↦ (hZ_law j).aemeasurable.mk (Z j)
  have hD'_meas : Measurable (fun ω (i : Fin B) (j : Fin n) ↦ D' i j ω) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ (hD_meas i j).measurable_mk
  have hZ'_meas : Measurable (fun ω (j : Fin n) ↦ Z' j ω) :=
    Measurable.of_eval fun j ↦ (hZ_law j).aemeasurable.measurable_mk
  have hD_ae : (fun ω i j ↦ D i j ω) =ᵐ[μ] (fun ω i j ↦ D' i j ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = D' i j ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hD_meas i j).ae_eq_mk
    exact hall.mono fun ω hω ↦ funext fun i ↦ funext fun j ↦ hω i j
  have hZ_ae : (fun ω j ↦ Z j ω) =ᵐ[μ] (fun ω j ↦ Z' j ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ j, Z j ω = Z' j ω :=
      ae_all_iff.mpr fun j ↦ (hZ_law j).aemeasurable.ae_eq_mk
    exact hall.mono fun ω hω ↦ funext fun j ↦ hω j
  have hDZ'_indep : IndepFun (fun ω i j ↦ D' i j ω) (fun ω j ↦ Z' j ω) μ :=
    hDZ_indep.congr hD_ae hZ_ae
  have hZ'_indep : iIndepFun Z' μ := hZ_indep.congr fun j ↦ (hZ_law j).aemeasurable.ae_eq_mk
  have hZ'_law : ∀ j : Fin n, HasLaw (Z' j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ :=
    fun j ↦ (hZ_law j).congr (hZ_law j).aemeasurable.ae_eq_mk.symm
  have hinner_eq : ∀ (Dmat : Fin B → Fin n → ℝ) (z : Fin n → ℝ),
      ⟪WithLp.toLp 2 z, sciForward Dmat u⟫ = ∑ j : Fin n, sciForward Dmat u j * z j := by
    intro Dmat z
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  let Bad : Set Ω := {ω | ε * √(2 * (n : ℝ)) * σ_z * ‖sciForward (fun i j ↦ D i j ω) u‖ <
      |⟪WithLp.toLp 2 (fun j ↦ Z j ω), sciForward (fun i j ↦ D i j ω) u⟫|}
  let Bad' : Set Ω := {ω | ε * √(2 * (n : ℝ)) * σ_z * ‖sciForward (fun i j ↦ D' i j ω) u‖ <
      |⟪WithLp.toLp 2 (fun j ↦ Z' j ω), sciForward (fun i j ↦ D' i j ω) u⟫|}
  have hBad_ae : Bad =ᵐ[μ] Bad' := by
    filter_upwards [hD_ae, hZ_ae] with ω hDω hZω
    simp [Bad, Bad', hDω, hZω]
  let E' : (Fin B → Fin n → Bool) → Set Ω :=
    fun d ↦ (fun ω i j ↦ D' i j ω) ⁻¹' {boolMaskToReal d}
  have hE'_meas : ∀ d, MeasurableSet (E' d) := fun d ↦
    hD'_meas (measurableSet_singleton (boolMaskToReal d))
  have hE'_disj : Pairwise (Function.onFun Disjoint E') := by
    intro d₁ d₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (boolMaskToReal_injective B n (h1.symm.trans h2))
  have hBad'_sub : Bad' ≤ᵐ[μ] (⋃ d : Fin B → Fin n → Bool, Bad' ∩ E' d) := by
    have hD'_bin : ∀ᵐ ω ∂μ, ∀ i j, D' i j ω = 0 ∨ D' i j ω = 1 := by
      filter_upwards [hD_bin, hD_ae] with ω hbin hDω i j
      have hDω' : D' i j ω = D i j ω := (congrFun (congrFun hDω i) j).symm
      rw [hDω']
      exact hbin i j
    filter_upwards [hD'_bin] with ω hω hBad'
    refine mem_iUnion.mpr ⟨fun i j ↦ decide (D' i j ω = 1), hBad', ?_⟩
    simp only [E', mem_preimage, mem_singleton_iff]
    ext i j
    rcases hω i j with h0 | h0 <;> simp [boolMaskToReal, h0]
  have hBad'_le : μ.real Bad' ≤ ∑ d : Fin B → Fin n → Bool, μ.real (Bad' ∩ E' d) := by
    have hdisj : ∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (Bad' ∩ E' d₁) (Bad' ∩ E' d₂) :=
      fun _ _ hne ↦ (hE'_disj hne).mono inter_subset_right inter_subset_right
    have hle1 : μ.real Bad' ≤ μ.real (⋃ d : Fin B → Fin n → Bool, Bad' ∩ E' d) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hBad'_sub)
    have hmeas_union : ∀ d, MeasurableSet (Bad' ∩ E' d) := by
      intro d
      have hBad'_meas : MeasurableSet Bad' := by
        have hc_norm : Continuous (fun Dmat : Fin B → Fin n → ℝ ↦ ‖sciForward Dmat u‖) := by
          refine continuous_norm.comp ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_)
          refine continuous_pi fun j ↦ ?_
          simp_rw [sciForward_apply]
          fun_prop
        have hm1 : Measurable (fun ω ↦ ε * √(2 * (n : ℝ)) * σ_z *
            ‖sciForward (fun i j ↦ D' i j ω) u‖) :=
          measurable_const.mul (hc_norm.measurable.comp hD'_meas)
        have hm2 : Measurable (fun ω ↦ |⟪WithLp.toLp 2 (fun j ↦ Z' j ω),
            sciForward (fun i j ↦ D' i j ω) u⟫|) := by
          simp_rw [hinner_eq]
          refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
          have hcomp : (fun ω ↦ sciForward (fun i j ↦ D' i j ω) u j * Z' j ω) =
              fun ω ↦ (∑ i : Fin B, D' i j ω * u (i, j)) * Z' j ω := by
            ext ω
            simp [sciForward_apply]
          rw [hcomp]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_pi_apply j |>.comp (measurable_pi_apply i |>.comp hD'_meas)).mul_const
              _).mul (measurable_pi_apply j |>.comp hZ'_meas)
        exact measurableSet_lt hm1 hm2
      exact hBad'_meas.inter (hE'_meas d)
    have hdisj' : Pairwise (Function.onFun Disjoint fun d ↦ Bad' ∩ E' d) :=
      fun d₁ d₂ hne ↦ hdisj d₁ d₂ hne
    have hsum_eq : μ.real (⋃ d : Fin B → Fin n → Bool, Bad' ∩ E' d) =
        ∑ d : Fin B → Fin n → Bool, μ.real (Bad' ∩ E' d) := by
      rw [measureReal_iUnion_fintype hdisj' hmeas_union]
    exact hle1.trans_eq hsum_eq
  have hterm : ∀ d : Fin B → Fin n → Bool,
      μ.real (Bad' ∩ E' d) ≤ (2 * Real.exp (-(n : ℝ) * ε ^ 2)) * μ.real (E' d) := by
    intro d
    let v := sciForward (boolMaskToReal d) u
    let TZ : Set (Fin n → ℝ) := {z : Fin n → ℝ | ε * √(2 * (n : ℝ)) * σ_z * ‖v‖ <
        |∑ j : Fin n, v j * z j|}
    have hTZ_meas : MeasurableSet TZ :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (measurable_pi_apply j)))
    have hpre_eq : Bad' ∩ E' d = ((fun ω j ↦ Z' j ω) ⁻¹' TZ) ∩ E' d := by
      ext ω
      constructor
      · rintro ⟨hB, hE⟩
        have hDω : ∀ i j, D' i j ω = boolMaskToReal d i j :=
          fun i j ↦ congrFun (congrFun hE i) j
        refine ⟨?_, hE⟩
        simp only [TZ, mem_preimage, mem_ofPred_eq]
        simpa [Bad', hDω, v, hinner_eq] using hB
      · rintro ⟨hT, hE⟩
        have hDω : ∀ i j, D' i j ω = boolMaskToReal d i j :=
          fun i j ↦ congrFun (congrFun hE i) j
        refine ⟨?_, hE⟩
        simp only [Bad', mem_ofPred_eq]
        simpa [TZ, hDω, v, hinner_eq] using hT
    rw [hpre_eq]
    have hind_meas := (indepFun_iff_measure_inter_preimage_eq_mul.mp hDZ'_indep.symm)
      TZ {boolMaskToReal d} hTZ_meas (measurableSet_singleton (boolMaskToReal d))
    have hreal_eq : μ.real (((fun ω j ↦ Z' j ω) ⁻¹' TZ) ∩ E' d) =
        μ.real ((fun ω j ↦ Z' j ω) ⁻¹' TZ) * μ.real (E' d) := by
      simp only [measureReal_def, E']
      rw [hind_meas, ENNReal.toReal_mul]
    rw [hreal_eq]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hTZ_eq : (fun ω j ↦ Z' j ω) ⁻¹' TZ =
        {ω | ε * √(2 * (n : ℝ)) * σ_z * ‖v‖ < |∑ j : Fin n, v j * Z' j ω|} := rfl
    rw [hTZ_eq]
    let thr : ℝ := ε * √(2 * (n : ℝ)) * σ_z * ‖v‖
    have hsub_le : {ω | thr < |∑ j : Fin n, v j * Z' j ω|} ⊆
        {ω | thr ≤ |∑ j : Fin n, v j * Z' j ω|} := by
      intro ω h
      simp only [mem_ofPred_eq] at h ⊢
      exact h.le
    rcases eq_or_lt_of_le (mul_nonneg hσ (norm_nonneg v)) with hzero | hpos
    · have hthr0 : thr = 0 := by
        dsimp [thr]
        rw [mul_assoc, ← hzero, mul_zero]
      have hvar0 : ∑ j ∈ Finset.univ, (v j) ^ 2 *
          (Real.toNNReal (σ_z ^ 2) : ℝ) = 0 := by
        have hvnorm : ∑ j : Fin n, (v j) ^ 2 = ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
        simp only [Real.coe_toNNReal _ (sq_nonneg σ_z), ← Finset.sum_mul, hvnorm]
        calc ‖v‖ ^ 2 * σ_z ^ 2 = (σ_z * ‖v‖) ^ 2 := by ring
          _ = 0 ^ 2 := by rw [← hzero]
          _ = 0 := by norm_num
      have hae0 := ae_sum_mul_eq_zero_of_hasLaw_gaussianReal_of_sum_eq_zero
        hZ'_indep hZ'_law v Finset.univ hvar0
      have hnull : μ {ω | thr < |∑ j : Fin n, v j * Z' j ω|} = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr
          (hae0.mono fun ω hω hlt ↦ by simp [hthr0, hω] at hlt)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
    · let V : ℝ := σ_z ^ 2 * ‖v‖ ^ 2
      have hV_pos : 0 < V := by
        dsimp [V]
        rw [← mul_pow]
        exact sq_pos_of_pos hpos
      have hsum_V : ∑ j ∈ Finset.univ, (v j) ^ 2 *
          (Real.toNNReal (σ_z ^ 2) : ℝ) ≤ V := by
        have hvnorm : ∑ j : Fin n, (v j) ^ 2 = ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
        simp only [Real.coe_toNNReal _ (sq_nonneg σ_z), ← Finset.sum_mul, hvnorm]
        exact le_of_eq (mul_comm _ _)
      have hthr_nn : 0 ≤ thr := by dsimp [thr]; positivity
      have htail := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal
        hZ'_indep hZ'_law v Finset.univ hthr_nn hV_pos hsum_V
      refine (measureReal_mono hsub_le).trans (htail.trans_eq ?_)
      congr 2
      dsimp [thr, V]
      have h2n_nn : 0 ≤ 2 * (n : ℝ) := by positivity
      have hσ_ne : σ_z ≠ 0 := by
        rintro rfl
        simp at hpos
      have hv_ne : ‖v‖ ≠ 0 := by
        intro hv
        rw [hv, mul_zero] at hpos
        exact hpos.false
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2n_nn]
      field_simp [hσ_ne, hv_ne]
  have hsum_E : ∑ d : Fin B → Fin n → Bool, μ.real (E' d) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hE'_disj hE'_meas]
    calc μ.real (⋃ d : Fin B → Fin n → Bool, E' d) ≤ μ.real Set.univ :=
          measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [measureReal_congr hBad_ae]
  calc μ.real Bad' ≤ ∑ d : Fin B → Fin n → Bool, μ.real (Bad' ∩ E' d) := hBad'_le
    _ ≤ ∑ d : Fin B → Fin n → Bool, (2 * Real.exp (-(n : ℝ) * ε ^ 2)) * μ.real (E' d) :=
        Finset.sum_le_sum fun d _ ↦ hterm d
    _ = (2 * Real.exp (-(n : ℝ) * ε ^ 2)) * ∑ d : Fin B → Fin n → Bool, μ.real (E' d) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.exp (-(n : ℝ) * ε ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_E (by positivity)
    _ = 2 * Real.exp (-(n : ℝ) * ε ^ 2) := mul_one _

/-- SCI scaling of `gaussianNoise_inner_tail`:
`P(|⟨z, H u⟩| > ε_z √(2 n B) σ_z ‖H u‖) ≤ 2 exp (-n B ε_z²)`. -/
theorem gaussianNoise_inner_tail_sci {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B n : ℕ} {D : Fin B → Fin n → Ω → ℝ} {Z : Fin n → Ω → ℝ} {σ_z ε_z : ℝ}
    (hσ : 0 ≤ σ_z) (hε : 0 ≤ ε_z)
    (hD_meas : ∀ i j, AEMeasurable (D i j) μ)
    (hD_bin : ∀ᵐ ω ∂μ, ∀ i j, D i j ω = 0 ∨ D i j ω = 1)
    (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 (Real.toNNReal (σ_z ^ 2))) μ)
    (hDZ_indep : IndepFun (fun ω i j ↦ D i j ω) (fun ω j ↦ Z j ω) μ)
    (u : EuclideanSpace ℝ (Fin B × Fin n)) :
    μ.real {ω | ε_z * √(2 * (n : ℝ) * (B : ℝ)) * σ_z *
        ‖sciForward (fun i j ↦ D i j ω) u‖ <
        |⟪WithLp.toLp 2 (fun j ↦ Z j ω), sciForward (fun i j ↦ D i j ω) u⟫|} ≤
      2 * Real.exp (-((n : ℝ) * (B : ℝ) * ε_z ^ 2)) := by
  have hsqrt : ε_z * √(2 * (n : ℝ) * (B : ℝ)) =
      (ε_z * √(B : ℝ)) * √(2 * (n : ℝ)) := by
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hexp : -(n : ℝ) * (ε_z * √(B : ℝ)) ^ 2 = -((n : ℝ) * (B : ℝ) * ε_z ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B)]
    ring
  simp_rw [hsqrt, ← hexp]
  exact gaussianNoise_inner_tail hσ (mul_nonneg hε (Real.sqrt_nonneg _))
    hD_meas hD_bin hZ_indep hZ_law hDZ_indep u

end ConditionalGaussianConcentration

end Papers.arxiv_2406_03694

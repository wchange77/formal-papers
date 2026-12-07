module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2303_02324.ExplodingOptimality

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Exploding Process Example (Sections 5.6 and 6)

Formalization of the unit-variance Gaussian exploding process example from Section 5.6 and the
`arctan` numerical model from Section 6 of Brucks, Banerjee, and Mishra (`arXiv:2303.02324v1`):

- Monotone likelihood ratio dominance `MLRDominates volume (gaussianPDFReal m₀ 1)
  (gaussianPDFReal m₁ 1)` for `m₀ ≤ m₁`.
- Explicit linear log-likelihood ratio `Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x)
  = m * (x - m / 2)` (Eq. 615) and continuity.
- Closed-form Kullback–Leibler divergence `InformationTheory.densityKLDiv volume
  (gaussianPDFReal m 1) (gaussianPDFReal 0 1) = m ^ 2 / 2` (Eq. 621), equality with
  `InformationTheory.klDiv`, and Cesàro convergence to `μ ^ 2 / 2` when `μ_seq → μ` (Eq. 630).
- Exact fourth moment `∫ x, x ^ 4 ∂gaussianReal 0 1 = 3` and uniform fourth central moment bound
  `∫ x, (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4
  ∂gaussianReal m 1 ≤ 3 * μ ^ 4` for `0 ≤ m ≤ μ` (Eq. 650).
- Infinite-horizon product-space realization `gaussianInfMeasure` and
  `gaussianChangePointMeasure` verifying `IsExplodingChangePointModel`, together with end-to-end
  KL convergence and EX-CUSUM asymptotic optimality instantiations for monotone `0 ≤ μ_n → μ > 0`
  and specifically for the Section 6 sequence `arctanMeanSeq n = Real.arctan n` converging to
  `π / 2`.

## Main declarations

- `Papers.arxiv_2303_02324.gaussianPDFReal_mlrDominates`
- `Papers.arxiv_2303_02324.gaussianPDFReal_log_div`
- `Papers.arxiv_2303_02324.continuous_gaussianPDFReal_log_div`
- `Papers.arxiv_2303_02324.gaussianPDFReal_densityKLDiv`
- `Papers.arxiv_2303_02324.gaussianPDFReal_klDiv_eq`
- `Papers.arxiv_2303_02324.gaussianPDFReal_cesaro_klDiv`
- `Papers.arxiv_2303_02324.gaussianReal_fourth_central_moment_id`
- `Papers.arxiv_2303_02324.gaussianPDFReal_llr_fourth_central_moment_le`
- `Papers.arxiv_2303_02324.gaussianInfMeasure`
- `Papers.arxiv_2303_02324.gaussianChangePointMeasure`
- `Papers.arxiv_2303_02324.isExplodingChangePointModel_gaussian`
- `Papers.arxiv_2303_02324.thm_KLDiverConv_gaussian`
- `Papers.arxiv_2303_02324.thm_exCusum_asymptotic_optimality_gaussian`
- `Papers.arxiv_2303_02324.arctanMeanSeq`
- `Papers.arxiv_2303_02324.thm_KLDiverConv_arctan`
- `Papers.arxiv_2303_02324.thm_exCusum_asymptotic_optimality_arctan`
- `Papers.arxiv_2303_02324.exists_nontrivial_gaussian_exploding_witness`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 5.6 (, lines 594–654): Eqs. 615, 621,
  626, 630, and 650, and asymptotic optimality for `0 ≤ μ_n ↑ μ`.
- `SQA_exploding_qcd.tex` Section 6 (, lines 656–661): `μ_n = arctan(n)`
  converging to `μ = π / 2`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_02324

/-! ### 1. Likelihood ratio and MLR dominance for unit-variance Gaussians -/

section GaussianMLR

/-- Closed-form ratio of two unit-variance Gaussian densities on `ℝ`. -/
theorem gaussianPDFReal_div_gaussianPDFReal (m₀ m₁ x : ℝ) :
    gaussianPDFReal m₁ 1 x / gaussianPDFReal m₀ 1 x =
      Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2)) := by
  have hnorm : (√(2 * Real.pi))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_div_mul_left _ _ hnorm, ← Real.exp_sub]
  congr 1
  ring

/-- Unit-variance Gaussian densities `𝒩(m₀, 1)` and `𝒩(m₁, 1)` satisfy monotone likelihood
ratio dominance `MLRDominates volume (gaussianPDFReal m₀ 1) (gaussianPDFReal m₁ 1)` whenever
`m₀ ≤ m₁` (Section 5.6). -/
theorem gaussianPDFReal_mlrDominates {m₀ m₁ : ℝ} (hm : m₀ ≤ m₁) :
    MLRDominates volume (gaussianPDFReal m₀ 1) (gaussianPDFReal m₁ 1) := by
  rw [mlrDominates_iff]
  refine ⟨measurable_gaussianPDFReal m₀ 1, measurable_gaussianPDFReal m₁ 1,
    fun x ↦ gaussianPDFReal_pos m₀ 1 x one_ne_zero,
    fun x ↦ gaussianPDFReal_nonneg m₁ 1 x,
    integral_gaussianPDFReal_eq_one m₀ one_ne_zero,
    integral_gaussianPDFReal_eq_one m₁ one_ne_zero, ?_⟩
  have hfun : (fun x ↦ gaussianPDFReal m₁ 1 x / gaussianPDFReal m₀ 1 x) =
      fun x ↦ Real.exp ((m₁ - m₀) * (x - (m₀ + m₁) / 2)) :=
    funext (gaussianPDFReal_div_gaussianPDFReal m₀ m₁)
  rw [hfun]
  intro x y hxy
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) (sub_nonneg.mpr hm))

/-- Explicit log-likelihood ratio between `𝒩(m, 1)` and `𝒩(0, 1)` (Section 5.6, Eq. 615):
`log (f_n(x) / g(x)) = m * (x - m / 2)`. -/
theorem gaussianPDFReal_log_div (m x : ℝ) :
    Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) = m * (x - m / 2) := by
  rw [gaussianPDFReal_div_gaussianPDFReal, Real.log_exp]
  ring

/-- Continuity of the log-likelihood ratio `x ↦ log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x)`
(Section 5.6). -/
theorem continuous_gaussianPDFReal_log_div (m : ℝ) :
    Continuous (fun x ↦ Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x)) := by
  simp_rw [gaussianPDFReal_log_div]
  fun_prop

end GaussianMLR

/-! ### 2. Kullback–Leibler divergence and Cesàro convergence (Eqs. 621–630) -/

section GaussianKL

/-- Kullback–Leibler divergence `D(𝒩(m, 1) ‖ 𝒩(0, 1)) = m ^ 2 / 2` (Section 5.6, Eq. 621). -/
theorem gaussianPDFReal_densityKLDiv (m : ℝ) :
    InformationTheory.densityKLDiv volume (gaussianPDFReal m 1) (gaussianPDFReal 0 1) =
      m ^ 2 / 2 := by
  rw [InformationTheory.densityKLDiv_def]
  have hrew : (fun x ↦ gaussianPDFReal m 1 x *
      Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x)) =
      fun x ↦ gaussianPDFReal m 1 x • (m * (x - m / 2)) := by
    ext x
    rw [gaussianPDFReal_log_div, smul_eq_mul]
  rw [hrew, ← integral_gaussianReal_eq_integral_smul (μ := m) (v := 1) one_ne_zero,
    integral_const_mul]
  have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal m 1) :=
    (memLp_id_gaussianReal (μ := m) (v := 1) 1).integrable le_rfl
  rw [integral_sub hid_int (integrable_const (m / 2)), integral_id_gaussianReal, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Equivalence of `InformationTheory.klDiv (gaussianReal m 1) (gaussianReal 0 1)` with
`m ^ 2 / 2`. -/
theorem gaussianPDFReal_klDiv_eq (m : ℝ) :
    (InformationTheory.klDiv (gaussianReal m 1) (gaussianReal 0 1)).toReal = m ^ 2 / 2 := by
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var m 0 (v := 1) one_ne_zero]
  norm_num

/-- Agreement between `InformationTheory.klDiv` and `InformationTheory.densityKLDiv` on unit
variance Gaussian densities. -/
theorem gaussianPDFReal_toReal_klDiv_eq_densityKLDiv (m : ℝ) :
    (InformationTheory.klDiv (gaussianReal m 1) (gaussianReal 0 1)).toReal =
      InformationTheory.densityKLDiv volume (gaussianPDFReal m 1) (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_klDiv_eq, gaussianPDFReal_densityKLDiv]

/-- Cesàro limit `(1 / n) * ∑_{k=1}^n D(𝒩(μ_{k-1}, 1) ‖ 𝒩(0, 1)) → μ ^ 2 / 2` whenever
`μ_seq → μ` (Section 5.6, Eq. 630). -/
theorem gaussianPDFReal_cesaro_klDiv {μ_seq : ℕ → ℝ} {μ : ℝ}
    (hμ : Tendsto μ_seq atTop (nhds μ)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
      InformationTheory.densityKLDiv volume
        (gaussianPDFReal (μ_seq (k - 1)) 1) (gaussianPDFReal 0 1))
      atTop (nhds (μ ^ 2 / 2)) := by
  have hlim : Tendsto (fun k : ℕ ↦ InformationTheory.densityKLDiv volume
      (gaussianPDFReal (μ_seq k) 1) (gaussianPDFReal 0 1)) atTop (nhds (μ ^ 2 / 2)) := by
    simp_rw [gaussianPDFReal_densityKLDiv]
    exact (hμ.pow 2).div_const 2
  have hces := Filter.Tendsto.cesaro hlim
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      InformationTheory.densityKLDiv volume (gaussianPDFReal (μ_seq i) 1)
        (gaussianPDFReal 0 1)) =
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        InformationTheory.densityKLDiv volume (gaussianPDFReal (μ_seq (k - 1)) 1)
          (gaussianPDFReal 0 1)) := by
    ext n
    rw [one_div]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp
  rwa [← heq]

end GaussianKL

/-! ### 3. Fourth central moment of the Gaussian log-likelihood ratio (Eq. 650) -/

section GaussianFourthMoment

/-- The fourth moment of the standard normal distribution `𝒩(0, 1)` is `3` (Section 5.6). -/
theorem gaussianReal_fourth_central_moment_id :
    ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

/-- Integrability of the fourth power of any affine function under `gaussianReal m 1`. -/
private theorem integrable_affine_pow_four (m a b : ℝ) :
    Integrable (fun x : ℝ ↦ (a * (x - b)) ^ 4) (gaussianReal m 1) := by
  have hmem : MemLp (fun x : ℝ ↦ a * (x - b)) (4 : ℝ≥0) (gaussianReal m 1) :=
    ((memLp_id_gaussianReal (μ := m) (v := 1) 4).sub (memLp_const b)).const_mul a
  have hint := hmem.integrable_norm_rpow (by norm_num) (by simp)
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact Even.pow_abs (by decide : Even 4) _

/-- Fourth-moment integrability of the Gaussian log-likelihood ratio under `𝒩(m, 1)`. -/
theorem integrable_gaussianPDFReal_llr_pow_four (m : ℝ) :
    Integrable (fun x ↦ (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x)) ^ 4)
      (gaussianReal m 1) := by
  simp_rw [gaussianPDFReal_log_div]
  exact integrable_affine_pow_four m m (m / 2)

/-- Fourth-moment integrability of the centered Gaussian log-likelihood ratio under `𝒩(m, 1)`. -/
theorem integrable_gaussianPDFReal_llr_centered_pow_four (m : ℝ) :
    Integrable (fun x ↦ (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4)
      (gaussianReal m 1) := by
  have heq : (fun x ↦ (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4) =
      fun x ↦ (m * (x - m)) ^ 4 := by
    ext x
    rw [gaussianPDFReal_log_div]
    ring
  rw [heq]
  exact integrable_affine_pow_four m m m

/-- Exact fourth central moment `𝔼_{X ∼ 𝒩(m, 1)}[(log(f_m(X)/g(X)) - m^2/2)^4] = 3 * m ^ 4`
(Section 5.6, Eq. 649). -/
theorem gaussianPDFReal_llr_fourth_central_moment_eq (m : ℝ) :
    ∫ x, (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4
      ∂gaussianReal m 1 = 3 * m ^ 4 := by
  have heq : (fun x ↦ (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4) =
      fun x ↦ m ^ 4 * (x - m) ^ 4 := by
    ext x
    rw [gaussianPDFReal_log_div]
    ring
  rw [heq, integral_const_mul, TauCeti.Probability.integral_sub_pow_four_gaussianReal m 1]
  simp only [NNReal.coe_one, one_pow, mul_one]
  ring

/-- Uniform fourth central moment bound `≤ 3 * μ ^ 4` for `0 ≤ m ≤ μ` (Section 5.6, Eq. 650). -/
theorem gaussianPDFReal_llr_fourth_central_moment_le {m μ : ℝ} (hm0 : 0 ≤ m) (hmμ : m ≤ μ) :
    ∫ x, (Real.log (gaussianPDFReal m 1 x / gaussianPDFReal 0 1 x) - m ^ 2 / 2) ^ 4
      ∂gaussianReal m 1 ≤ 3 * μ ^ 4 := by
  rw [gaussianPDFReal_llr_fourth_central_moment_eq]
  gcongr

end GaussianFourthMoment

/-! ### 4. Infinite-horizon product space, optimality, and Section 6 `arctan` model -/

section ProductSpaceWitness

/-- Pre-change infinite-product Gaussian measure `P_∞ = ⨂_{k ≥ 0} 𝒩(0, 1)` on `ℕ → ℝ`. -/
noncomputable def gaussianInfMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `gaussianInfMeasure`. -/
theorem gaussianInfMeasure_def :
    gaussianInfMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

/-- Post-change infinite-product Gaussian measure `P_ν` on `ℕ → ℝ` for change point `ν ≥ 1`:
coordinate `k` (corresponding to `X_{k+1}`) has law `𝒩(0, 1)` when `k + 1 < ν` and
`𝒩(μ_{k + 1 - ν}, 1)` when `ν ≤ k + 1`. -/
noncomputable def gaussianChangePointMeasure (μ_seq : ℕ → ℝ) (ν : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun k : ℕ ↦ if k + 1 < ν then gaussianReal 0 1
    else gaussianReal (μ_seq (k + 1 - ν)) 1)

/-- Definitional unfolding of `gaussianChangePointMeasure`. -/
theorem gaussianChangePointMeasure_def (μ_seq : ℕ → ℝ) (ν : ℕ) :
    gaussianChangePointMeasure μ_seq ν =
      Measure.infinitePi (fun k : ℕ ↦ if k + 1 < ν then gaussianReal 0 1
        else gaussianReal (μ_seq (k + 1 - ν)) 1) := by rfl

/-- Any monotone nondecreasing nonnegative mean sequence `0 ≤ μ_0 ≤ μ_1 ≤ ...` yields a genuine
infinite-horizon exploding change-point model on `ℕ → ℝ` with coordinate projections
`X_n(ω) = ω(n - 1)` for `n ≥ 1` (Section 5.6). -/
theorem isExplodingChangePointModel_gaussian {μ_seq : ℕ → ℝ}
    (h0 : 0 ≤ μ_seq 0) (hmono : Monotone μ_seq) :
    IsExplodingChangePointModel gaussianInfMeasure (gaussianChangePointMeasure μ_seq) volume
      (fun n (ω : ℕ → ℝ) ↦ ω (n - 1)) (gaussianPDFReal 0 1)
      (fun n ↦ gaussianPDFReal (μ_seq n) 1) := by
  have hprob_inf : IsProbabilityMeasure gaussianInfMeasure := by
    rw [gaussianInfMeasure_def]
    infer_instance
  have hinst_nu : ∀ ν k : ℕ, IsProbabilityMeasure
      (if k + 1 < ν then gaussianReal 0 1 else gaussianReal (μ_seq (k + 1 - ν)) 1) := by
    intro ν k
    split_ifs <;> infer_instance
  have hprob_nu : ∀ ν ≥ 1, IsProbabilityMeasure (gaussianChangePointMeasure μ_seq ν) := by
    intro ν _
    rw [gaussianChangePointMeasure_def]
    have := hinst_nu ν
    infer_instance
  rw [isExplodingChangePointModel_iff]
  refine ⟨hprob_inf, hprob_nu, fun n _ ↦ measurable_pi_apply (n - 1),
    gaussianPDFReal_mlrDominates h0,
    fun n ↦ gaussianPDFReal_mlrDominates (hmono (Nat.le_succ n)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [gaussianInfMeasure_def]
    simpa [Nat.add_sub_cancel] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)
  · intro n _
    rw [gaussianInfMeasure_def, Measure.infinitePi_map_eval,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  · intro ν _
    rw [gaussianChangePointMeasure_def]
    have := hinst_nu ν
    simpa [Nat.add_sub_cancel] using
      iIndepFun_infinitePi
        (P := fun k : ℕ ↦ if k + 1 < ν then gaussianReal 0 1
          else gaussianReal (μ_seq (k + 1 - ν)) 1)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  · intro ν _ n hn1 hnν
    rw [gaussianChangePointMeasure_def]
    have := hinst_nu ν
    rw [Measure.infinitePi_map_eval]
    have hlt : n - 1 + 1 < ν := by omega
    rw [ite_eq_left hlt, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  · intro ν _ n hn1 hνn
    rw [gaussianChangePointMeasure_def]
    have := hinst_nu ν
    rw [Measure.infinitePi_map_eval]
    have hnlt : ¬ (n - 1 + 1 < ν) := by omega
    have hsub : n - 1 + 1 - ν = n - ν := by omega
    rw [ite_eq_right hnlt, hsub, gaussianReal_of_var_ne_zero (μ_seq (n - ν)) one_ne_zero,
      gaussianPDF_def]

/-- Almost-sure KL divergence convergence for the unit-variance Gaussian exploding change-point
model with `0 ≤ μ_0 ≤ μ_1 ≤ ...` converging to `μ` (Section 5.6). -/
theorem thm_KLDiverConv_gaussian {μ_seq : ℕ → ℝ} {μ : ℝ}
    (h0 : 0 ≤ μ_seq 0) (hmono : Monotone μ_seq) (hμ : Tendsto μ_seq atTop (nhds μ)) :
    ∀ᵐ ω ∂gaussianChangePointMeasure μ_seq 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        Real.log (gaussianPDFReal (μ_seq (k - 1)) 1 (ω (k - 1)) /
          gaussianPDFReal 0 1 (ω (k - 1)))) atTop (nhds (μ ^ 2 / 2)) := by
  refine thm_KLDiverConv_of_density (isExplodingChangePointModel_gaussian h0 hmono)
    (C := 3 * μ ^ 4) (fun k ↦ ?_) (fun k ↦ ?_) (gaussianPDFReal_cesaro_klDiv hμ)
  · rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (μ_seq k) one_ne_zero]
    exact integrable_gaussianPDFReal_llr_pow_four (μ_seq k)
  · rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (μ_seq k) one_ne_zero,
      gaussianPDFReal_densityKLDiv]
    exact gaussianPDFReal_llr_fourth_central_moment_le
      (h0.trans (hmono (Nat.zero_le k)))
      (ge_of_tendsto hμ (eventually_atTop.mpr ⟨k, fun _ hn ↦ hmono hn⟩))

/-- Asymptotic optimality of EX-CUSUM for the unit-variance Gaussian exploding change-point model
with `0 ≤ μ_0 ≤ μ_1 ≤ ...` converging to `μ > 0` (Section 5.6). -/
theorem thm_exCusum_asymptotic_optimality_gaussian {μ_seq : ℕ → ℝ} {μ : ℝ}
    (h0 : 0 ≤ μ_seq 0) (hmono : Monotone μ_seq) (hμ_pos : 0 < μ)
    (hμ : Tendsto μ_seq atTop (nhds μ)) :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω (n - 1)
    let g : ℝ → ℝ := gaussianPDFReal 0 1
    let f : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal (μ_seq n) 1
    let ℱ := obsFiltration X (isExplodingChangePointModel_gaussian h0 hmono).measurable_X
    let τ_ec := fun γ : ℝ ↦ exCusumStoppingTime g f X (Real.log γ)
    let I : ℝ := μ ^ 2 / 2
    (∀ γ : ℝ, IsStoppingTime ℱ (τ_ec γ) ∧
      ENNReal.ofReal γ ≤ arlFalseAlarm gaussianInfMeasure (τ_ec γ)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      pollakWorstCaseDelay (gaussianChangePointMeasure μ_seq) (τ_ec γ) ≤
        lordenWorstCaseDelay (gaussianChangePointMeasure μ_seq) ℱ (τ_ec γ) ∧
      lordenWorstCaseDelay (gaussianChangePointMeasure μ_seq) ℱ (τ_ec γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I) ∧
      pollakWorstCaseDelay (gaussianChangePointMeasure μ_seq) (τ_ec γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀, ∀ τ : (ℕ → ℝ) → WithTop ℕ,
      IsStoppingTime ℱ τ → ENNReal.ofReal γ ≤ arlFalseAlarm gaussianInfMeasure τ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤
          pollakWorstCaseDelay (gaussianChangePointMeasure μ_seq) τ ∧
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤
          lordenWorstCaseDelay (gaussianChangePointMeasure μ_seq) ℱ τ ∧
        pollakWorstCaseDelay (gaussianChangePointMeasure μ_seq) (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) * pollakWorstCaseDelay (gaussianChangePointMeasure μ_seq) τ ∧
        lordenWorstCaseDelay (gaussianChangePointMeasure μ_seq) ℱ (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) *
            lordenWorstCaseDelay (gaussianChangePointMeasure μ_seq) ℱ τ) := by
  refine thm_exCusum_asymptotic_optimality_of_density
    (isExplodingChangePointModel_gaussian h0 hmono) (C := 3 * μ ^ 4)
    (fun k ↦ ?_) (fun k ↦ ?_) (by positivity) (gaussianPDFReal_cesaro_klDiv hμ)
  · rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (μ_seq k) one_ne_zero]
    exact integrable_gaussianPDFReal_llr_pow_four (μ_seq k)
  · rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (μ_seq k) one_ne_zero,
      gaussianPDFReal_densityKLDiv]
    exact gaussianPDFReal_llr_fourth_central_moment_le
      (h0.trans (hmono (Nat.zero_le k)))
      (ge_of_tendsto hμ (eventually_atTop.mpr ⟨k, fun _ hn ↦ hmono hn⟩))

/-- Mean sequence `μ_n = arctan(n)` from Section 6. -/
noncomputable def arctanMeanSeq (n : ℕ) : ℝ :=
  Real.arctan (n : ℝ)

/-- Definitional unfolding of `arctanMeanSeq`. -/
theorem arctanMeanSeq_def (n : ℕ) : arctanMeanSeq n = Real.arctan (n : ℝ) := by rfl

/-- Nonnegativity of `arctanMeanSeq`. -/
theorem arctanMeanSeq_nonneg (n : ℕ) : 0 ≤ arctanMeanSeq n :=
  Real.arctan_nonneg.mpr (Nat.cast_nonneg n)

/-- Monotonicity of `arctanMeanSeq`. -/
theorem arctanMeanSeq_mono : Monotone arctanMeanSeq :=
  fun _ _ hab ↦ Real.arctan_mono (Nat.cast_le.mpr hab)

/-- Upper bound `arctanMeanSeq n ≤ π / 2`. -/
theorem arctanMeanSeq_le_pi_div_two (n : ℕ) : arctanMeanSeq n ≤ Real.pi / 2 :=
  (Real.arctan_lt_pi_div_two (n : ℝ)).le

/-- Limit `arctanMeanSeq n → π / 2` as `n → ∞` (Section 6). -/
theorem tendsto_arctanMeanSeq : Tendsto arctanMeanSeq atTop (nhds (Real.pi / 2)) :=
  (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp tendsto_natCast_atTop_atTop

/-- Almost-sure KL divergence convergence for the Section 6 `arctan` Gaussian model with
`I = (π / 2) ^ 2 / 2`. -/
theorem thm_KLDiverConv_arctan :
    ∀ᵐ ω ∂gaussianChangePointMeasure arctanMeanSeq 1,
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        Real.log (gaussianPDFReal (arctanMeanSeq (k - 1)) 1 (ω (k - 1)) /
          gaussianPDFReal 0 1 (ω (k - 1)))) atTop (nhds ((Real.pi / 2) ^ 2 / 2)) :=
  thm_KLDiverConv_gaussian (arctanMeanSeq_nonneg 0) arctanMeanSeq_mono tendsto_arctanMeanSeq

/-- End-to-end asymptotic optimality of EX-CUSUM for the Section 6 `arctan` Gaussian model
(`μ_n = arctan(n) → π / 2`, `I = (π / 2) ^ 2 / 2`). -/
theorem thm_exCusum_asymptotic_optimality_arctan :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω (n - 1)
    let g : ℝ → ℝ := gaussianPDFReal 0 1
    let f : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal (arctanMeanSeq n) 1
    let ℱ := obsFiltration X
      (isExplodingChangePointModel_gaussian (arctanMeanSeq_nonneg 0)
        arctanMeanSeq_mono).measurable_X
    let τ_ec := fun γ : ℝ ↦ exCusumStoppingTime g f X (Real.log γ)
    let I : ℝ := (Real.pi / 2) ^ 2 / 2
    (∀ γ : ℝ, IsStoppingTime ℱ (τ_ec γ) ∧
      ENNReal.ofReal γ ≤ arlFalseAlarm gaussianInfMeasure (τ_ec γ)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      pollakWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) (τ_ec γ) ≤
        lordenWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) ℱ (τ_ec γ) ∧
      lordenWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) ℱ (τ_ec γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I) ∧
      pollakWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) (τ_ec γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀, ∀ τ : (ℕ → ℝ) → WithTop ℕ,
      IsStoppingTime ℱ τ → ENNReal.ofReal γ ≤ arlFalseAlarm gaussianInfMeasure τ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤
          pollakWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) τ ∧
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤
          lordenWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) ℱ τ ∧
        pollakWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) *
            pollakWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) τ ∧
        lordenWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) ℱ (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) *
            lordenWorstCaseDelay (gaussianChangePointMeasure arctanMeanSeq) ℱ τ) :=
  thm_exCusum_asymptotic_optimality_gaussian
    (arctanMeanSeq_nonneg 0) arctanMeanSeq_mono (by positivity) tendsto_arctanMeanSeq

/-- Non-vacuity and Section 6 witness (`μ_n = arctan(n) → π / 2`): on the infinite product space
`ℕ → ℝ`, the Gaussian change-point model with `g = 𝒩(0, 1)` and `f_n = 𝒩(arctan(n), 1)` is a
valid exploding change-point model whose KL divergences have Cesàro limit `I = (π / 2)^2 / 2 > 0`
and whose log-likelihood ratios have fourth central moments uniformly bounded by
`C = 3 * (π / 2)^4`. -/
theorem exists_nontrivial_gaussian_exploding_witness :
    ∃ (P_inf : Measure (ℕ → ℝ)) (P_nu : ℕ → Measure (ℕ → ℝ))
      (X : ℕ → (ℕ → ℝ) → ℝ) (g : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (I C : ℝ),
      0 < I ∧
      IsExplodingChangePointModel P_inf P_nu volume X g f ∧
      (∀ k : ℕ, Integrable (fun x ↦ (Real.log (f k x / g x)) ^ 4)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (f k x)))) ∧
      (∀ k : ℕ, ∫ x, (Real.log (f k x / g x) - InformationTheory.densityKLDiv volume (f k) g) ^ 4
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f k x))) ≤ C) ∧
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        InformationTheory.densityKLDiv volume (f (k - 1)) g) atTop (nhds I) := by
  refine ⟨gaussianInfMeasure, gaussianChangePointMeasure arctanMeanSeq,
    fun n (ω : ℕ → ℝ) ↦ ω (n - 1), gaussianPDFReal 0 1,
    fun k ↦ gaussianPDFReal (arctanMeanSeq k) 1,
    (Real.pi / 2) ^ 2 / 2, 3 * (Real.pi / 2) ^ 4,
    by positivity,
    isExplodingChangePointModel_gaussian (arctanMeanSeq_nonneg 0) arctanMeanSeq_mono,
    ?_, ?_, gaussianPDFReal_cesaro_klDiv tendsto_arctanMeanSeq⟩
  · intro k
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (arctanMeanSeq k) one_ne_zero]
    exact integrable_gaussianPDFReal_llr_pow_four (arctanMeanSeq k)
  · intro k
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero (arctanMeanSeq k) one_ne_zero,
      gaussianPDFReal_densityKLDiv]
    exact gaussianPDFReal_llr_fourth_central_moment_le
      (arctanMeanSeq_nonneg k) (arctanMeanSeq_le_pi_div_two k)

end ProductSpaceWitness

end Papers.arxiv_2303_02324

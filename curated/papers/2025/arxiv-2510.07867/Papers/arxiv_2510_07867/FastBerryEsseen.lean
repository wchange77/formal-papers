module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07867.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Berry–Esseen Bounds and Moment-Matched Sub-Gaussian Inhabitants

This module establishes the classical and higher-order (moment-matched) Berry–Esseen bounds on the
normal-approximation discrepancy `normalApproxGap p m`, together with Gaussian and strictly
non-Gaussian smooth bimodal inhabitants of `MemMomentMatchedSubGaussianClass`, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.07867».normalApproxGap_le_berryEsseen`: classical Berry–Esseen bound
  $g(m) \le 27 \rho_{\mathrm{p}} / (\sigma_{\mathrm{p}}^3 \sqrt{m})$.
- `Papers.«arxiv-2510.07867».normalApproxGap_le_of_memSubExponentialClass`: sub-exponential
  normal-approximation rate $g(m) \le 729 c^3 / \sqrt{m}$ over $\mathcal{P}_{\mathrm{SE}}(c)$.
- `Papers.«arxiv-2510.07867».normalApproxGap_le_of_memMomentMatchedSubGaussianClass`: class-uniform
  higher-order Berry–Esseen rate $g(m) \le \tilde{C}_3(s, c, M) / m^{(s - 1) / 2}$ over
  $\mathcal{P}_{\mathrm{SG}}^s(c, M)$ ($s \ge 3$).
- `Papers.«arxiv-2510.07867».memSubGaussianClass_gaussianReal`,
  `Papers.«arxiv-2510.07867».memSubExponentialClass_gaussianReal`,
  `Papers.«arxiv-2510.07867».memMomentMatchedSubGaussianClass_gaussianReal`: Gaussian distributions
  inhabit $\mathcal{P}_{\mathrm{SG}}$, $\mathcal{P}_{\mathrm{SE}}$, and
  $\mathcal{P}_{\mathrm{SG}}^s$.
- `Papers.«arxiv-2510.07867».bimodalSmoothRademacher`,
  `Papers.«arxiv-2510.07867».memMomentMatchedSubGaussianClass_bimodalSmoothRademacher`: the smooth
  bimodal mixture
  $\frac{1}{2} \mathcal{N}(\sqrt{3/4}, 1/4) + \frac{1}{2} \mathcal{N}(-\sqrt{3/4}, 1/4)$
  is a genuinely non-Gaussian inhabitant of $\mathcal{P}_{\mathrm{SG}}^3$.

## Source correspondence

- Appendix A.4 (`apendice.tex:281-283`) -> `normalApproxGap_le_berryEsseen`,
  `normalApproxGap_le_of_memSubExponentialClass`
- Definition 4.1 (`paper.tex:437-443`) & Appendix A.5 (`apendice.tex:306-313`) ->
  `normalApproxGap_le_of_memMomentMatchedSubGaussianClass`,
  `memMomentMatchedSubGaussianClass_gaussianReal`,
  `memMomentMatchedSubGaussianClass_bimodalSmoothRademacher`
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Standardized Sum Representation and Classical Sub-Exponential Berry–Esseen -/

private lemma centeredMeanCdf_eq_standardized_pi {p : Measure ℝ} [IsProbabilityMeasure p]
    (hσ : 0 < distStdDev p) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) =
      (Measure.pi fun _ : Fin m ↦
          p.map (fun x : ℝ ↦ (x - distMean p) / distStdDev p)).real
        {z : Fin m → ℝ | (Real.sqrt m)⁻¹ * ∑ j : Fin m, z j ≤ t} := by
  let φ : ℝ → ℝ := fun x ↦ (x - distMean p) / distStdDev p
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ p) (f := fun _ : Fin m ↦ φ)
    fun _ ↦ hφ_meas.aemeasurable
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hscale_pos : 0 < distStdDev p / Real.sqrt m := div_pos hσ hsqrtm_pos
  rw [centeredMeanCdf_def, centeredMeanLaw_def,
    Measure.cdf_map _ _ (measurable_centeredBlockAvg m (distMean p)).aemeasurable]
  have hpre : centeredBlockAvg m (distMean p) ⁻¹' Iic (distStdDev p * t / Real.sqrt m) =
      (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ φ (x i)) ⁻¹'
        {z : Fin m → ℝ | (Real.sqrt m)⁻¹ * ∑ j : Fin m, z j ≤ t} := by
    ext y; simp only [mem_preimage, mem_Iic, centeredBlockAvg_def, φ]
    change (m : ℝ)⁻¹ * (∑ j : Fin m, y j) - distMean p ≤ distStdDev p * t / Real.sqrt m ↔
      (Real.sqrt m)⁻¹ * ∑ j : Fin m, (y j - distMean p) / distStdDev p ≤ t
    have hrewrite : (m : ℝ)⁻¹ * (∑ j : Fin m, y j) - distMean p =
        (distStdDev p / Real.sqrt m) *
          ((Real.sqrt m)⁻¹ * ∑ j : Fin m, (y j - distMean p) / distStdDev p) := by
      have hsum_div : (∑ j : Fin m, (y j - distMean p) / distStdDev p) =
          (distStdDev p)⁻¹ * ((∑ j : Fin m, y j) - (m : ℝ) * distMean p) := by
        simp only [div_eq_inv_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_div]; field_simp [hm_pos.ne', hsqrtm_pos.ne', hσ.ne']
      rw [Real.sq_sqrt hm_pos.le]; ring
    rw [hrewrite, show distStdDev p * t / Real.sqrt m = (distStdDev p / Real.sqrt m) * t by ring,
      mul_le_mul_iff_right₀ hscale_pos]
  have hset_meas : MeasurableSet {z : Fin m → ℝ | (Real.sqrt m)⁻¹ * ∑ j : Fin m, z j ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcomp_meas : Measurable (fun x : Fin m → ℝ ↦ fun i : Fin m ↦ φ (x i)) :=
    measurable_pi_iff.mpr fun j ↦ hφ_meas.comp (measurable_pi_apply j)
  change (Measure.pi fun _ : Fin m ↦ p).real _ = (Measure.pi fun _ : Fin m ↦ p.map φ).real _
  rw [hpre, ← hmap_pi, Measure.real, Measure.real, Measure.map_apply hcomp_meas hset_meas]

/-- Classical Berry–Esseen bound on `normalApproxGap p m` for any probability distribution `p`
with finite third absolute central moment and positive standard deviation. -/
theorem normalApproxGap_le_berryEsseen {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp2 : MemLp (id : ℝ → ℝ) 2 p)
    (hint3 : Integrable (fun x : ℝ ↦ |x - distMean p| ^ (3 : ℕ)) p)
    (hσ : 0 < distStdDev p) {m : ℕ} (hm : 1 ≤ m) :
    normalApproxGap p m ≤ 27 * absCentralMoment p 3 / (distStdDev p ^ 3 * Real.sqrt m) := by
  let φ : ℝ → ℝ := fun x ↦ (x - distMean p) / distStdDev p
  have hφ_meas : Measurable φ := by fun_prop
  let ν : Measure ℝ := p.map φ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  let Qπ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  let Y : ℕ → (Fin m → ℝ) → ℝ := fun j z ↦ if h : j < m then z ⟨j, h⟩ else 0
  have hY_eq {j : ℕ} (hj : j < m) : Y j = fun z : Fin m → ℝ ↦ z ⟨j, hj⟩ :=
    funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hj)
  have hY_meas : ∀ j < m, AEMeasurable (Y j) Qπ := fun j hj ↦ by
    rw [hY_eq hj]; exact (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable
  have hind_Y : iIndepFun ((Finset.range m).restrict Y) Qπ := by
    let emb : Finset.range m → Fin m := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hemb_inj : Function.Injective emb := fun a b hab ↦ Subtype.ext (Fin.mk.inj_iff.mp hab)
    refine ((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp hemb_inj).congr
      (fun j ↦ Eventually.of_forall fun z ↦ by simp [emb, hY_eq (Finset.mem_range.mp j.2)])
  have hν_int3 : Integrable (fun u : ℝ ↦ |u| ^ 3) ν := by
    dsimp only [ν]
    rw [integrable_map_measure (g := fun u : ℝ ↦ |u| ^ 3) (by fun_prop) hφ_meas.aemeasurable,
      Function.comp_def, show (fun x : ℝ ↦ |φ x| ^ 3) =
        fun x : ℝ ↦ (distStdDev p ^ 3)⁻¹ * |x - distMean p| ^ 3 by
        ext x; dsimp [φ]; rw [abs_div, abs_of_pos hσ, div_pow, div_eq_inv_mul]]
    exact hint3.const_mul _
  have hp_int1 : Integrable (fun x : ℝ ↦ x) p := hp2.integrable one_le_two
  have hν_mean : ∫ u : ℝ, u ∂ν = 0 := by
    dsimp only [ν]; rw [integral_map hφ_meas.aemeasurable (f := fun u : ℝ ↦ u) (by fun_prop)]
    dsimp [φ]; simp only [div_eq_inv_mul, integral_const_mul]
    rw [integral_sub hp_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
       ← distMean_def, sub_self, mul_zero]
  have hν_sq : ∫ u : ℝ, u ^ 2 ∂ν = 1 := by
    dsimp only [ν]; rw [integral_map hφ_meas.aemeasurable (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)]
    have hvar_eq : variance id p = ∫ x : ℝ, (x - p[id]) ^ 2 ∂p :=
      variance_eq_integral hp2.aemeasurable
    rw [show (fun x : ℝ ↦ φ x ^ 2) = fun x : ℝ ↦ (distStdDev p ^ 2)⁻¹ * (x - p[id]) ^ 2 by
      ext x; dsimp [φ]; rw [← distMean_def, div_pow, div_eq_inv_mul],
      integral_const_mul, ← hvar_eq, ← sq_distStdDev]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')
  have hmp (i : Fin m) : MeasurePreserving (fun z : Fin m → ℝ ↦ z i) Qπ ν :=
    measurePreserving_eval (fun _ : Fin m ↦ ν) i
  have hY_int3 : ∀ j < m, Integrable (fun z ↦ |Y j z| ^ 3) Qπ := fun j hj ↦ by
    rw [hY_eq hj]
    exact (integrable_map_measure (μ := Qπ) (g := fun u : ℝ ↦ |u| ^ 3) (by fun_prop)
      (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable).mp ((hmp ⟨j, hj⟩).map_eq ▸ hν_int3)
  have hY_mean : ∀ j < m, ∫ z, Y j z ∂Qπ = 0 := fun j hj ↦ by
    rw [hY_eq hj]
    have hi := integral_map (μ := Qπ) (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable
      (f := fun u : ℝ ↦ u) (by fun_prop)
    rw [(hmp ⟨j, hj⟩).map_eq] at hi; exact hi.symm.trans hν_mean
  have hY_var_sum : ∑ j ∈ Finset.range m, ∫ z, Y j z ^ 2 ∂Qπ = (m : ℝ) := by
    have hterm : ∀ j ∈ Finset.range m, ∫ z, Y j z ^ 2 ∂Qπ = 1 := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; rw [hY_eq hj']
      have hi := integral_map (μ := Qπ) (measurable_pi_apply (⟨j, hj'⟩ : Fin m)).aemeasurable
        (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)
      rw [(hmp ⟨j, hj'⟩).map_eq] at hi; exact hi.symm.trans hν_sq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hY_cube_sum : ∑ j ∈ Finset.range m, ∫ z, |Y j z| ^ 3 ∂Qπ =
      (m : ℝ) * (absCentralMoment p 3 / distStdDev p ^ 3) := by
    have hν_cube : ∫ u : ℝ, |u| ^ 3 ∂ν = absCentralMoment p 3 / distStdDev p ^ 3 := by
      dsimp only [ν]
      rw [integral_map hφ_meas.aemeasurable (f := fun u : ℝ ↦ |u| ^ 3) (by fun_prop),
        absCentralMoment_def, show (fun x : ℝ ↦ |φ x| ^ 3) =
          fun x : ℝ ↦ (distStdDev p ^ 3)⁻¹ * |x - distMean p| ^ (3 : ℝ) by
          ext x; dsimp [φ]; rw [abs_div, abs_of_pos hσ, div_pow, div_eq_inv_mul]; norm_num,
        integral_const_mul, div_eq_inv_mul]
    have hterm : ∀ j ∈ Finset.range m, ∫ z, |Y j z| ^ 3 ∂Qπ =
        absCentralMoment p 3 / distStdDev p ^ 3 := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; rw [hY_eq hj']
      have hi := integral_map (μ := Qπ) (measurable_pi_apply (⟨j, hj'⟩ : Fin m)).aemeasurable
        (f := fun u : ℝ ↦ |u| ^ 3) (by fun_prop)
      rw [(hmp ⟨j, hj'⟩).map_eq] at hi; exact hi.symm.trans hν_cube
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [normalApproxGap_le_iff]; intro t
  have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hY_meas hind_Y hY_int3 hY_mean (by rw [hY_var_sum]; exact hm_pos) t
  rw [centeredMeanCdf_eq_standardized_pi hσ hm t, stdNormalCdf_def]
  have hsum_eq : ∀ z : Fin m → ℝ, ∑ j ∈ Finset.range m, Y j z = ∑ j : Fin m, z j := fun z ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Y j z)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hY_eq j.2]
  simp_rw [hY_var_sum, hsum_eq] at hbe; refine hbe.trans_eq ?_
  rw [hY_cube_sum, show (m : ℝ) ^ (-(3 / 2 : ℝ)) = ((Real.sqrt m) ^ 3)⁻¹ by
    rw [Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num, show (Real.sqrt m) ^ 3 = (m : ℝ) * Real.sqrt m by
      calc (Real.sqrt m) ^ 3 = (Real.sqrt m) ^ 2 * Real.sqrt m := by ring
        _ = (m : ℝ) * Real.sqrt m := by rw [Real.sq_sqrt hm_pos.le]]
  field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne', hσ.ne']

/-- Sub-exponential Berry–Esseen bound: for any `p` in `MemSubExponentialClass c p` with
`0 < distStdDev p` and `1 ≤ m`, `normalApproxGap p m ≤ 729 * c ^ 3 / Real.sqrt m`. -/
theorem normalApproxGap_le_of_memSubExponentialClass {c : ℝ} {p : Measure ℝ}
    (hp : MemSubExponentialClass c p) (hσ : 0 < distStdDev p) {m : ℕ} (hm : 1 ≤ m) :
    normalApproxGap p m ≤ 729 * c ^ 3 / Real.sqrt m := by
  have := hp.memFiniteTwo.isProb; have hc := hp.const_pos
  have hint3 : Integrable (fun x : ℝ ↦ |x - distMean p| ^ (3 : ℕ)) p :=
    (hp.integrable_central_rpow 3 (by norm_num)).congr (Eventually.of_forall fun _ ↦ by norm_num)
  have hmom3 : absCentralMoment p 3 ≤ 27 * c ^ 3 * distStdDev p ^ 3 := by
    have hg := hp.moment_growth 3 (by norm_num); have hnn := absCentralMoment_nonneg p 3
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / 3 : ℝ)) hg (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Real.rpow_mul hnn, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one] at hpow
    norm_num at hpow; nlinarith
  refine (normalApproxGap_le_berryEsseen (hp.memFiniteTwo.memLp_two_of_two_le le_rfl)
    hint3 hσ hm).trans ?_
  calc 27 * absCentralMoment p 3 / (distStdDev p ^ 3 * Real.sqrt m)
      ≤ 27 * (27 * c ^ 3 * distStdDev p ^ 3) / (distStdDev p ^ 3 * Real.sqrt m) := by gcongr
    _ = 729 * c ^ 3 / Real.sqrt m := by field_simp [pow_ne_zero 3 hσ.ne']; ring

/-! ### 2. Gaussian Moment Bounds and Fast Berry–Esseen for Moment-Matched Sub-Gaussian Laws -/

private lemma nat_pow_div_factorial_le_exp (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
    (Real.sum_le_exp_of_nonneg hx (k + 1))

private lemma sub_pow_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma pow_mul_exp_neg_sq_div_eight_le (s : ℕ) (hs : 1 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    t ^ s * Real.exp (-(t ^ 2 / 8)) ≤
      (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * (t * Real.exp (-(t ^ 2 / 16))) := by
  have hsplit : t ^ s * Real.exp (-(t ^ 2 / 8)) =
      (t ^ (s - 1) * Real.exp (-(t ^ 2 / 16))) * (t * Real.exp (-(t ^ 2 / 16))) := by
    have hs_eq : t ^ s = t ^ (s - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
    rw [hs_eq, show -(t ^ 2 / 8) = -(t ^ 2 / 16) + -(t ^ 2 / 16) by ring, Real.exp_add]; ring
  rw [hsplit]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hexp_ge := nat_pow_div_factorial_le_exp (s - 1) (t ^ 2 / 16) (by positivity)
  have hfac_pos : (0 : ℝ) < ((s - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ (s - 1) := by positivity
  have hts : t ^ (s - 1) ≤
      (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * Real.exp (t ^ 2 / 16) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hf1 : (1 : ℝ) ≤ ((s - 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      have h16_1 : (1 : ℝ) ≤ (16 : ℝ) ^ (s - 1) := one_le_pow₀ (by norm_num)
      exact (pow_le_one₀ ht ht1).trans
        (by nlinarith [mul_le_mul h16_1 hf1 zero_le_one (by positivity),
          Real.one_le_exp (by positivity : 0 ≤ t ^ 2 / 16)])
    · rw [div_pow, div_div] at hexp_ge
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (mul_pos h16_pos hfac_pos).le
      rw [mul_div_cancel₀ _ (mul_pos h16_pos hfac_pos).ne'] at hmul
      exact (by rw [← pow_mul]; exact pow_le_pow_right₀ ht1.le (by omega) :
        t ^ (s - 1) ≤ (t ^ 2) ^ (s - 1)).trans hmul
  calc t ^ (s - 1) * Real.exp (-(t ^ 2 / 16))
      ≤ ((16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * Real.exp (t ^ 2 / 16)) *
          Real.exp (-(t ^ 2 / 16)) := mul_le_mul_of_nonneg_right hts (Real.exp_nonneg _)
    _ = (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma intervalIntegral_mul_exp_neg_sq_div_sixteen_le (T : ℝ) :
    (∫ t in (0 : ℝ)..T, t * Real.exp (-(t ^ 2 / 16))) ≤ 8 := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -8 * Real.exp (-(s ^ 2 / 16))) (t * Real.exp (-(t ^ 2 / 16))) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 16)))
        (Real.exp (-(t ^ 2 / 16)) * (-(2 * t / 16))) t := by
      convert (((hasDerivAt_pow 2 t).div_const 16).neg).exp using 2; simp
    exact (hexp.const_mul (-8)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one]
  linarith [Real.exp_pos (-(T ^ 2 / 16))]

private lemma gaussian_abs_rpow_integrable_and_le {s : ℝ} (hs : 2 ≤ s) :
    Integrable (fun z : ℝ ↦ |z| ^ s) (gaussianReal 0 1) ∧
      (∫ z : ℝ, |z| ^ s ∂gaussianReal 0 1) ^ (1 / s) ≤ 4 * Real.sqrt s := by
  have hs_pos : 0 < s := by linarith
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  let m : ℕ := ⌈s / 2⌉₊
  have hm_ge : s ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (s / 2); linarith
  have hm_lt : 2 * (m : ℝ) < 2 * s := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ s / 2)]
  have h2m_int : Integrable (fun z : ℝ ↦ z ^ (2 * m)) (gaussianReal 0 1) := by
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero, mul_zero] at hm_ge; linarith
    have hLp := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      ((2 * m : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
    refine ((hLp.norm_rpow (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top _)).integrable le_rfl).mono' (by fun_prop)
      (Eventually.of_forall fun z ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]
    rw [pow_mul, pow_mul |z|, sq_abs, abs_of_nonneg (by positivity)]
  have hpt : ∀ z : ℝ, (|z| / Real.sqrt s) ^ s ≤ 1 + z ^ (2 * m) / s ^ m := fun z ↦ by
    let w : ℝ := |z| / Real.sqrt s
    have hw_nn : 0 ≤ w := div_nonneg (abs_nonneg z) hsqrt_pos.le
    have hw2m : w ^ (2 * m) = z ^ (2 * m) / s ^ m := by
      dsimp [w]; rw [div_pow, pow_mul, sq_abs, ← pow_mul z 2 m, pow_mul (Real.sqrt s) 2 m,
        Real.sq_sqrt hs_pos.le]
    have hw2m_nn : 0 ≤ z ^ (2 * m) / s ^ m := by rw [← hw2m]; positivity
    rcases le_or_gt w 1 with hle | hgt
    · linarith [Real.rpow_le_one hw_nn hle hs_pos.le]
    · have h2 := Real.rpow_le_rpow_of_exponent_le hgt.le hm_ge
      rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, hw2m] at h2
      linarith
  have hscale_eq : ∀ z : ℝ, |z| ^ s = (Real.sqrt s) ^ s * (|z| / Real.sqrt s) ^ s := fun z ↦ by
    rw [Real.div_rpow (abs_nonneg z) hsqrt_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hsqrt_pos s).ne']
  have hmaj_int : Integrable (fun z : ℝ ↦ 1 + z ^ (2 * m) / s ^ m) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add (h2m_int.div_const (s ^ m))
  have hint_scaled : Integrable (fun z : ℝ ↦ (|z| / Real.sqrt s) ^ s) (gaussianReal 0 1) :=
    hmaj_int.mono' (((continuous_abs.div_const _).rpow_const
      fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg z)
          hsqrt_pos.le) s)]; exact hpt z)
  refine ⟨by simp_rw [hscale_eq]; exact hint_scaled.const_mul _, ?_⟩
  have hdf_le : ((2 * m - 1).doubleFactorial : ℝ) ≤ (2 * (m : ℝ)) ^ m := by
    have hnat : (2 * m - 1).doubleFactorial ≤ (2 * m) ^ m := by
      clear * -; induction m with
      | zero => simp
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | _
        · simp
        · rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, Nat.doubleFactorial_add_two,
            show (2 * k - 1) + 2 = 2 * (k + 1) - 1 by omega, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))
    exact_mod_cast hnat
  have hint_scaled_le : ∫ z : ℝ, (|z| / Real.sqrt s) ^ s ∂gaussianReal 0 1 ≤ 4 ^ s := by
    have hmono := integral_mono hint_scaled hmaj_int hpt
    have hint_2m_val : ∫ z : ℝ, z ^ (2 * m) ∂gaussianReal 0 1 =
        ((2 * m - 1).doubleFactorial : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    rw [integral_add (integrable_const _) (h2m_int.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, hint_2m_val] at hmono
    have hquot : ((2 * m - 1).doubleFactorial : ℝ) / s ^ m ≤ (2 : ℝ) ^ m := by
      rw [div_le_iff₀ (pow_pos hs_pos m)]
      exact hdf_le.trans ((pow_le_pow_left₀ (by positivity) hm_lt.le m).trans_eq (mul_pow 2 s m))
    have h1_add : 1 + (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * s := by
      push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ s / 2)]
    have hpow4 : (2 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ s := by
      rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)) by rw [Real.rpow_natCast],
        show (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1_le
    linarith
  have hint_le : ∫ z : ℝ, |z| ^ s ∂gaussianReal 0 1 ≤ (4 * Real.sqrt s) ^ s := by
    simp_rw [hscale_eq]
    rw [integral_const_mul, Real.mul_rpow (by norm_num) hsqrt_pos.le, mul_comm (4 ^ s)]
    exact mul_le_mul_of_nonneg_left hint_scaled_le (by positivity)
  have hnn : 0 ≤ ∫ z : ℝ, |z| ^ s ∂gaussianReal 0 1 :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) s
  have hrpow := Real.rpow_le_rpow hnn hint_le (by positivity : 0 ≤ 1 / s)
  rwa [← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.sqrt s),
    mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow

private lemma one_sub_cos_ge_of_dist_two_pi_int {θ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdist : ∀ k : ℤ, δ ≤ |θ - 2 * Real.pi * (k : ℝ)|) :
    δ ^ 2 / 3 ≤ 1 - Real.cos θ := by
  let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  let ψ : ℝ := θ - 2 * Real.pi * (k : ℝ)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hψ_ge : -Real.pi ≤ ψ := by
    dsimp [ψ, k]; have hle := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
    nlinarith [mul_le_mul_of_nonneg_left hle h2pi_pos.le,
      mul_div_cancel₀ (θ + Real.pi) h2pi_pos.ne']
  have hψ_le : ψ ≤ Real.pi := by
    dsimp [ψ, k]; have hlt := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
    nlinarith [mul_lt_mul_of_pos_left hlt h2pi_pos, mul_div_cancel₀ (θ + Real.pi) h2pi_pos.ne']
  rw [show θ = ψ + (k : ℝ) * (2 * Real.pi) by dsimp [ψ]; ring, Real.cos_add_int_mul_two_pi,
    ← Real.cos_abs ψ]
  have habs_ge : δ ≤ |ψ| := hdist k
  have habs_le_pi : |ψ| ≤ Real.pi := abs_le.mpr ⟨hψ_ge, hψ_le⟩
  rcases le_or_gt |ψ| 1 with h1 | h1
  · have hc := ProbabilityTheory.cos_le_one_sub_sq_div_two_add_abs_cube_div_six |ψ|
    rw [abs_of_nonneg (abs_nonneg ψ), sq_abs] at hc
    have hcube : |ψ| ^ 3 ≤ ψ ^ 2 := by
      calc |ψ| ^ 3 = |ψ| * |ψ| ^ 2 := by ring
        _ ≤ 1 * |ψ| ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ψ ^ 2 := by rw [one_mul, sq_abs]
    linarith [show δ ^ 2 ≤ ψ ^ 2 by rw [← sq_abs ψ]; exact pow_le_pow_left₀ hδ0.le habs_ge 2]
  · have hcos_anti : Real.cos |ψ| ≤ Real.cos 1 :=
      Real.strictAntiOn_cos.antitoneOn (by constructor <;> [norm_num; linarith [Real.pi_gt_three]])
        ⟨by positivity, habs_le_pi⟩ h1.le
    have hc1 := ProbabilityTheory.cos_le_one_sub_sq_div_two_add_abs_cube_div_six 1
    norm_num at hc1; linarith [pow_le_one₀ hδ0.le hδ1 (n := 2)]

private lemma uniform_cramer_bound_of_le_smul_volume
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {M B4 c₀ : ℝ}
    (hM : 0 < M) (hB4 : 4 ≤ B4) (hc₀ : 0 < c₀)
    (hint1 : Integrable (fun z : ℝ ↦ z) ν) (hint2 : Integrable (fun z : ℝ ↦ z ^ 2) ν)
    (hint4 : Integrable (fun z : ℝ ↦ z ^ 4) ν)
    (hmean : ∫ z : ℝ, z ∂ν = 0) (hvar : ∫ z : ℝ, z ^ 2 ∂ν = 1)
    (hdiff4 : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(ν.prod ν) ≤ B4)
    (hvol : ν ≤ ENNReal.ofReal M • volume) :
    ∀ u : ℝ, c₀ ≤ |u| →
      ‖charFun ν u‖ ≤
        Real.exp (-((min (1 : ℝ) (1 / (16 * B4 * M * (Real.sqrt (2 * B4) + 2 / c₀)))) ^ 2 /
          (48 * B4))) := by
  let R : ℝ := Real.sqrt (2 * B4)
  have hR_sq : R ^ 2 = 2 * B4 := Real.sq_sqrt (by linarith)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  let δ : ℝ := min 1 (1 / (16 * B4 * M * (R + 2 / c₀)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  let δ₀ : ℝ := δ ^ 2 / (48 * B4)
  intro u hu
  wlog hu_pos : 0 ≤ u generalizing u
  · have hneg := this (-u) (by rwa [abs_neg]) (by linarith)
    rwa [charFun_neg, RCLike.norm_conj] at hneg
  rw [abs_of_nonneg hu_pos] at hu; have hu_strict : 0 < u := hc₀.trans_le hu
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ (p.1 - p.2) ^ 2 ∧ (p.1 - p.2) ^ 2 ≤ R ^ 2}
  have hsq_diff_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) := by fun_prop
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const hsq_diff_meas).inter
      (measurableSet_le hsq_diff_meas measurable_const)
  have hp_sq1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ν.prod ν) := hint2.comp_fst ν
  have hp_sq2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ν.prod ν) := hint2.comp_snd ν
  have hp_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ν.prod ν) := hint1.mul_prod hint1
  have hp_diff2 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (ν.prod ν) :=
    ((hp_sq1.add hp_sq2).sub (hp_mul.const_mul 2)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hp_diff4 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4) (ν.prod ν) :=
    (((hint4.comp_fst ν).add (hint4.comp_snd ν)).const_mul 8).mono' (by fun_prop)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sub_pow_four_le p.1 p.2)
  have hint_W : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(ν.prod ν) = 2 := by
    simp_rw [show ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2)
      from fun _ ↦ by ring]
    rw [integral_sub (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (hp_sq1.add hp_sq2) (hp_mul.const_mul 2),
      integral_add hp_sq1 hp_sq2, integral_const_mul,
      show ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(ν.prod ν) = ∫ z : ℝ, z ^ 2 ∂ν by
        simpa using integral_prod_mul (μ := ν) (ν := ν) (f := fun z ↦ z ^ 2) (g := fun _ ↦ 1),
      show ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(ν.prod ν) = ∫ z : ℝ, z ^ 2 ∂ν by
        simpa using integral_prod_mul (μ := ν) (ν := ν) (f := fun _ ↦ 1) (g := fun z ↦ z ^ 2),
      integral_prod_mul (μ := ν) (ν := ν) (f := fun z ↦ z) (g := fun y ↦ y), hmean, hvar]
    ring
  have hA_prob : 1 / (4 * B4) ≤ (ν.prod ν).real A := by
    let indA : ℝ × ℝ → ℝ := A.indicator fun _ ↦ R ^ 2
    have hindA_int : Integrable indA (ν.prod ν) := (integrable_const (R ^ 2)).indicator hA_meas
    have hmajA : Integrable (fun p : ℝ × ℝ ↦ 1 + indA p + (p.1 - p.2) ^ 4 / R ^ 2) (ν.prod ν) :=
      ((integrable_const (1 : ℝ)).add hindA_int).add (hp_diff4.div_const (R ^ 2))
    have hpt : ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ≤ 1 + indA p + (p.1 - p.2) ^ 4 / R ^ 2 := fun p ↦ by
      have h4_nn : 0 ≤ (p.1 - p.2) ^ 4 / R ^ 2 := by positivity
      have hind_nn : 0 ≤ indA p := indicator_nonneg (fun _ _ ↦ by positivity) p
      rcases lt_or_ge ((p.1 - p.2) ^ 2) 1 with hlt1 | hge1
      · linarith
      · rcases le_or_gt ((p.1 - p.2) ^ 2) (R ^ 2) with hleR | hgtR
        · have hmemA : p ∈ A := ⟨hge1, hleR⟩
          linarith [show indA p = R ^ 2 from indicator_of_mem hmemA _]
        · linarith [show (p.1 - p.2) ^ 2 ≤ (p.1 - p.2) ^ 4 / R ^ 2 by
            rw [le_div_iff₀ (by positivity : 0 < R ^ 2)]; nlinarith]
    have hmono := integral_mono hp_diff2 hmajA hpt
    rw [hint_W, integral_add (f := fun p : ℝ × ℝ ↦ 1 + indA p)
        (g := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 4 / R ^ 2)
        ((integrable_const _).add hindA_int) (hp_diff4.div_const _),
      integral_add (integrable_const _) hindA_int, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hA_meas, smul_eq_mul, integral_div, hR_sq] at hmono
    have hq : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂(ν.prod ν)) / (2 * B4) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  let S : Set (ℝ × ℝ) := {p ∈ A | 1 - Real.cos (u * (p.1 - p.2)) < δ ^ 2 / 3}
  have hcos_meas : Measurable (fun p : ℝ × ℝ ↦ 1 - Real.cos (u * (p.1 - p.2))) := by fun_prop
  have hS_meas : MeasurableSet S := hA_meas.inter (measurableSet_lt hcos_meas measurable_const)
  let Ku : ℕ := ⌊(u * R + 1) / (2 * Real.pi)⌋₊
  have hslice_le : ∀ y : ℝ, ν ((Prod.mk · y) ⁻¹' S) ≤
      ENNReal.ofReal (2 * M * δ * (R + 2 / c₀)) := fun y ↦ by
    let idx : Finset ℤ := Finset.Icc (-(Ku : ℤ)) (Ku : ℤ)
    let J : ℤ → Set ℝ := fun k ↦
      Icc (y + (2 * Real.pi * (k : ℝ) - δ) / u) (y + (2 * Real.pi * (k : ℝ) + δ) / u)
    have hsub : ((Prod.mk · y) ⁻¹' S) ⊆ ⋃ k ∈ idx, J k := fun x hx ↦ by
      rcases hx with ⟨⟨_, hleR⟩, _⟩
      have habs_xy : |x - y| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hleR).trans_eq (Real.sqrt_sq hR_pos.le)
      by_contra hnot
      have hdist : ∀ k : ℤ, δ ≤ |u * (x - y) - 2 * Real.pi * (k : ℝ)| := fun k ↦ by
        by_contra hlt_k; push Not at hlt_k
        have hk_abs : |(k : ℝ)| ≤ (u * R + 1) / (2 * Real.pi) := by
          have habs_uxy : |u * (x - y)| ≤ u * R := by
            rw [abs_mul, abs_of_pos hu_strict]
            exact mul_le_mul_of_nonneg_left habs_xy hu_strict.le
          have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (u * (x - y))
          rw [abs_sub_comm] at htri
          have h2pi_k : |2 * Real.pi * (k : ℝ)| ≤ u * R + 1 := by linarith
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2pi_k
          exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by linarith)
        have hk_mem : k ∈ idx := by
          have hnat_abs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
            rcases le_or_gt 0 k with hk0 | hk0
            · have hk0_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
              have hk_eq : k = (k.natAbs : ℤ) := by omega
              conv_rhs => rw [abs_of_nonneg hk0_r, hk_eq]
              simp
            · have hk_eq : k = -(k.natAbs : ℤ) := by omega
              conv_rhs => rw [hk_eq]
              simp
          have hk_nat : k.natAbs ≤ Ku := Nat.le_floor (hnat_abs.trans_le hk_abs)
          rw [Finset.mem_Icc]; omega
        obtain ⟨hl, hr⟩ := abs_lt.mp hlt_k
        have hxJ : x ∈ J k := ⟨by rw [add_div_eq_mul_add_div _ _ hu_strict.ne',
            div_le_iff₀ hu_strict]; linarith,
          by rw [add_div_eq_mul_add_div _ _ hu_strict.ne', le_div_iff₀ hu_strict]; linarith⟩
        exact hnot (mem_iUnion₂.mpr ⟨k, hk_mem, hxJ⟩)
      linarith [one_sub_cos_ge_of_dist_two_pi_int hδ_pos hδ_le_one hdist]
    have hJk_le : ∀ k ∈ idx, ν (J k) ≤ ENNReal.ofReal (2 * M * δ / u) := fun k _ ↦ by
      calc ν (J k) ≤ (ENNReal.ofReal M • volume) (J k) := hvol (J k)
        _ = ENNReal.ofReal M * ENNReal.ofReal (2 * δ / u) := by
            rw [smul_apply, smul_eq_mul]; dsimp [J]; rw [Real.volume_Icc]; congr 2; ring
        _ = ENNReal.ofReal (2 * M * δ / u) := by rw [← ENNReal.ofReal_mul hM.le]; congr 1; ring
    calc ν ((Prod.mk · y) ⁻¹' S)
        ≤ ∑ k ∈ idx, ν (J k) := (measure_mono hsub).trans (measure_biUnion_finset_le idx J)
      _ ≤ ∑ _k ∈ idx, ENNReal.ofReal (2 * M * δ / u) := Finset.sum_le_sum hJk_le
      _ = ENNReal.ofReal ((idx.card : ℝ) * (2 * M * δ / u)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * M * δ * (R + 2 / c₀)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard_nat : idx.card = 2 * Ku + 1 := by dsimp [idx]; rw [Int.card_Icc]; omega
            have hcard_eq : (idx.card : ℝ) = 2 * (Ku : ℝ) + 1 := by rw [hcard_nat]; push_cast; ring
            have hKu_le : (Ku : ℝ) ≤ (u * R + 1) / (2 * Real.pi) := Nat.floor_le (by positivity)
            have hcard_le : (idx.card : ℝ) ≤ u * R + 2 * (u / c₀) := by
              have h2 := mul_le_mul_of_nonneg_left hKu_le (by norm_num : (0 : ℝ) ≤ 2)
              have hdiv : 2 * ((u * R + 1) / (2 * Real.pi)) ≤ (u * R + 1) / 3 := by
                rw [show 2 * ((u * R + 1) / (2 * Real.pi)) = (u * R + 1) / Real.pi by
                  field_simp [Real.pi_pos.ne']]
                exact div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
              linarith [(le_div_iff₀ hc₀).mpr (by linarith : 1 * c₀ ≤ u),
                show (0 : ℝ) ≤ u * R from by positivity]
            exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq
              (by field_simp [hu_strict.ne'])
  have hS_prob : (ν.prod ν).real S ≤ 1 / (8 * B4) := by
    have hsymm : (ν.prod ν) S = ∫⁻ y, ν ((Prod.mk · y) ⁻¹' S) ∂ν := by
      rw [← Measure.prod_swap (μ := ν) (ν := ν), Measure.map_apply measurable_swap hS_meas,
        Measure.prod_apply (measurable_swap hS_meas)]; rfl
    have hprod_S : (ν.prod ν) S ≤ ENNReal.ofReal (2 * M * δ * (R + 2 / c₀)) := by
      rw [hsymm]; exact (lintegral_mono hslice_le).trans (by simp)
    have hreal : (ν.prod ν).real S ≤ 2 * M * δ * (R + 2 / c₀) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_S).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    refine hreal.trans ((?_ : 2 * M * δ * (R + 2 / c₀) ≤
      2 * M * (1 / (16 * B4 * M * (R + 2 / c₀))) * (R + 2 / c₀)).trans_eq ?_)
    · gcongr; exact min_le_right _ _
    · have hden : R + 2 / c₀ ≠ 0 := (by positivity : 0 < R + 2 / c₀).ne'
      field_simp [hM.ne', (by linarith : B4 ≠ 0), hden]; ring
  have hAS_prob : 1 / (8 * B4) ≤ (ν.prod ν).real (A \ S) := by
    have hsub : A ⊆ (A \ S) ∪ S := fun p hp ↦
      if hpS : p ∈ S then Or.inr hpS else Or.inl ⟨hp, hpS⟩
    have hm_sub := (measureReal_mono (μ := ν.prod ν) hsub).trans (measureReal_union_le _ _)
    linarith [show 1 / (4 * B4) = 2 * (1 / (8 * B4)) by ring]
  have hnorm_sq : ‖charFun ν u‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (u * (p.1 - p.2)) ∂(ν.prod ν) := by
    have hcexp_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (((u * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)) (ν.prod ν) :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hprod : ((‖charFun ν u‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp (((u * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) ∂(ν.prod ν) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg, charFun_apply_real,
        charFun_apply_real, ← integral_prod_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    have hre := congrArg RCLike.re hprod; rw [← integral_re hcexp_int] at hre
    change ‖charFun ν u‖ ^ 2 = _ at hre
    exact hre.trans <| integral_congr_ae <| Eventually.of_forall fun p ↦ by
      change (Complex.exp (((u * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)).re = _
      rw [Complex.exp_ofReal_mul_I_re]
  have hp_cos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (u * (p.1 - p.2))) (ν.prod ν) :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hone_sub_sq : 2 * δ₀ ≤ 1 - ‖charFun ν u‖ ^ 2 := by
    rw [show 1 - ‖charFun ν u‖ ^ 2 =
        ∫ p : ℝ × ℝ, (1 - Real.cos (u * (p.1 - p.2))) ∂(ν.prod ν) by
      rw [integral_sub (integrable_const 1) hp_cos, integral_const, probReal_univ, one_smul,
        hnorm_sq]]
    let indAS : ℝ × ℝ → ℝ := (A \ S).indicator fun _ ↦ δ ^ 2 / 3
    have hpt : ∀ p : ℝ × ℝ, indAS p ≤ 1 - Real.cos (u * (p.1 - p.2)) := fun p ↦ by
      by_cases hp : p ∈ A \ S
      · rw [show indAS p = δ ^ 2 / 3 from indicator_of_mem hp _]
        exact not_lt.mp fun hlt ↦ hp.2 ⟨hp.1, hlt⟩
      · rw [show indAS p = 0 from indicator_of_notMem hp _]
        linarith [Real.cos_le_one (u * (p.1 - p.2))]
    have hmono := integral_mono ((integrable_const _).indicator (hA_meas.diff hS_meas))
      ((integrable_const (1 : ℝ)).sub hp_cos) hpt
    rw [integral_indicator_const _ (hA_meas.diff hS_meas), smul_eq_mul] at hmono
    refine (?_ : 2 * δ₀ ≤ (ν.prod ν).real (A \ S) * (δ ^ 2 / 3)).trans hmono
    dsimp [δ₀]; exact (by ring : 2 * (δ ^ 2 / (48 * B4)) = (1 / (8 * B4)) * (δ ^ 2 / 3)).trans_le
      (mul_le_mul_of_nonneg_right hAS_prob (by positivity))
  have h1_sub_pos : 0 ≤ 1 - δ₀ := by
    dsimp [δ₀]; linarith [(div_le_one (by linarith : 0 < 48 * B4)).mpr
      ((pow_le_one₀ hδ_pos.le hδ_le_one (n := 2)).trans (by linarith))]
  have hnorm_le : ‖charFun ν u‖ ≤ 1 - δ₀ :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg δ₀]) h1_sub_pos
  have hexp_le := Real.add_one_le_exp (-δ₀)
  dsimp only [δ₀, δ, R] at hnorm_le hexp_le; linarith

private lemma normalApproxGap_le_of_standardized_charFun_bounds
    {p : Measure ℝ} [IsProbabilityMeasure p] (hσ : 0 < distStdDev p)
    {s m : ℕ} (hs : 3 ≤ s) (hm_ge2 : 2 ≤ m)
    {Ks c₀ β : ℝ} (hKs : 0 < Ks) (hc₀ : 0 < c₀) (hβ : 0 < β) (hβ_c0 : β ≤ c₀ ^ 2 / 2)
    (hcf_diff : ∀ u : ℝ,
      ‖charFun (p.map (fun x ↦ (x - distMean p) / distStdDev p)) u -
          Complex.exp (-(u ^ 2 / 2))‖ ≤ Ks * |u| ^ (s + 1))
    (hcf_low : ∀ u : ℝ, |u| ≤ c₀ →
      ‖charFun (p.map (fun x ↦ (x - distMean p) / distStdDev p)) u‖ ≤ Real.exp (-(u ^ 2 / 4)))
    (hcf_high : ∀ u : ℝ, c₀ ≤ |u| →
      ‖charFun (p.map (fun x ↦ (x - distMean p) / distStdDev p)) u‖ ≤ Real.exp (-β)) :
    normalApproxGap p m ≤
      (2 / Real.pi *
          (Ks * (8 * (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) +
            2 * ((s - 1).factorial : ℝ) / (c₀ * β ^ (s - 1))) +
        24 / Real.pi) / (m : ℝ) ^ (((s : ℝ) - 1) / 2) := by
  have hm : 1 ≤ m := by omega
  let ν : Measure ℝ := p.map (fun x ↦ (x - distMean p) / distStdDev p)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Qπ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  let Sm : (Fin m → ℝ) → ℝ := fun z ↦ (Real.sqrt m)⁻¹ * ∑ j : Fin m, z j
  have hSm_meas : Measurable Sm := by fun_prop
  let μS : Measure ℝ := Qπ.map Sm
  have hμS_prob : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff hSm_meas.aemeasurable).mpr inferInstance
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hcf_μS : ∀ t : ℝ, charFun μS t = (charFun ν (t / Real.sqrt m)) ^ m := fun t ↦ by
    let W : Fin m → (Fin m → ℝ) → ℝ := fun j z ↦ (Real.sqrt m)⁻¹ * z j
    have hind_W : iIndepFun W Qπ := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ u ↦ (Real.sqrt m)⁻¹ * u) (fun _ ↦ measurable_const_mul _)
    have hprod := (hind_W.restrict Finset.univ).charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ ((measurable_const_mul _).comp (measurable_pi_apply j)).aemeasurable)
    have hval := congrFun hprod t; simp only [Finset.prod_apply] at hval
    have hSm_sum : (fun ω : Fin m → ℝ ↦
        ∑ i : Fin m, ((fun x : ℝ ↦ (Real.sqrt m)⁻¹ * x) ∘ fun f : Fin m → ℝ ↦ f i) ω) = Sm := by
      ext z; simp [Sm, Finset.mul_sum]
    rw [hSm_sum] at hval; change charFun μS t = _ at hval; rw [hval]
    have hfactor : ∀ j : Fin m,
        charFun (Qπ.map ((fun x : ℝ ↦ (Real.sqrt m)⁻¹ * x) ∘ fun f : Fin m → ℝ ↦ f j)) t =
          charFun ν (t / Real.sqrt m) := fun j ↦ by
      have hmp_j : Qπ.map (fun f : Fin m → ℝ ↦ f j) = ν :=
        (measurePreserving_eval (fun _ : Fin m ↦ ν) j).map_eq
      have hmap_Wj : Qπ.map ((fun x : ℝ ↦ (Real.sqrt m)⁻¹ * x) ∘ fun f : Fin m → ℝ ↦ f j) =
          ν.map (fun u : ℝ ↦ (Real.sqrt m)⁻¹ * u) := by
        rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ (Real.sqrt m)⁻¹ * x)
          (measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) j), hmp_j]
      rw [hmap_Wj, charFun_apply_real, charFun_apply_real,
        integral_map (by fun_prop : Measurable fun u : ℝ ↦ (Real.sqrt m)⁻¹ * u).aemeasurable
          (f := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by
        dsimp only; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        exact congrArg Complex.exp (congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I)
          (by rw [div_eq_inv_mul]; ring)))
    simp [hfactor]
  let T : ℝ := (m : ℝ) ^ (((s : ℝ) - 1) / 2)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hm_pos _
  let rate : ℝ := 1 / T
  have hrate_pos : 0 < rate := div_pos zero_lt_one hT_pos
  have hrate_rpow : rate = (m : ℝ) ^ (-(((s : ℝ) - 1) / 2)) := by
    dsimp [rate, T]; rw [Real.rpow_neg hm_pos.le, one_div]
  let g_dom : ℝ → ℝ := fun t ↦
    Ks * rate * (t ^ s * Real.exp (-(t ^ 2 / 8))) + 2 * Real.exp (-β * (m : ℝ)) / c₀
  have hg_cont : Continuous g_dom := by fun_prop
  have hquot_le : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t ≤ g_dom t := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1; rw [hcf_μS t]
    rcases le_or_gt t (c₀ * Real.sqrt m) with hlow | hhigh
    · have hu_le : |t / Real.sqrt m| ≤ c₀ := by
        rw [abs_of_pos (div_pos ht_pos hsqrtm_pos), div_le_iff₀ hsqrtm_pos]; exact hlow
      let a : ℕ → ℂ := fun _ ↦ charFun ν (t / Real.sqrt m)
      let b : ℕ → ℂ := fun _ ↦ Complex.exp (-((t / Real.sqrt m) ^ 2 / 2))
      let Mj : ℕ → ℝ := fun _ ↦ Real.exp (-((t / Real.sqrt m) ^ 2 / 4))
      have ha_le : ∀ j ∈ Finset.range m, ‖a j‖ ≤ Mj j := fun _ _ ↦ hcf_low _ hu_le
      have hb_le : ∀ j ∈ Finset.range m, ‖b j‖ ≤ Mj j := fun _ _ ↦ by
        dsimp [b, Mj]
        rw [show -(((t : ℂ) / (Real.sqrt m : ℂ)) ^ 2 / 2) =
          (((-((t / Real.sqrt m) ^ 2 / 2)) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t / Real.sqrt m)])
      have hprod_b : ∏ j ∈ Finset.range m, b j = Complex.exp (-(t ^ 2 / 2)) := by
        dsimp [b]; rw [Finset.prod_const, Finset.card_range, ← Complex.exp_nat_mul]; congr 1
        have hsq : (Real.sqrt m : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast Real.sq_sqrt hm_pos.le
        rw [div_pow, hsq]; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
      have htele := ProbabilityTheory.norm_prod_sub_prod_le_sum_erase (Finset.range m) ha_le hb_le
      rw [show ∏ j ∈ Finset.range m, a j = (charFun ν (t / Real.sqrt m)) ^ m by simp [a],
        hprod_b] at htele
      have herase_le : ∀ k ∈ Finset.range m,
          ∏ j ∈ (Finset.range m).erase k, Mj j ≤ Real.exp (-(t ^ 2 / 8)) := fun k hk ↦ by
        dsimp [Mj]
        rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        rw [div_pow, Real.sq_sqrt hm_pos.le, div_div, mul_comm (m : ℝ) 4]
        have hm1 : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hm]; linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge2]
        have hmul := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ t ^ 2 / (4 * (m : ℝ)))
        linarith [show (m : ℝ) / 2 * (t ^ 2 / (4 * (m : ℝ))) = t ^ 2 / 8 by
          field_simp [hm_pos.ne']; ring]
      have hdiff_k : ∀ k ∈ Finset.range m,
          ‖a k - b k‖ ≤ Ks * (t / Real.sqrt m) ^ (s + 1) := fun _ _ ↦ by
        dsimp [a, b]
        rw [show -(((t : ℂ) / (Real.sqrt m : ℂ)) ^ 2 / 2) =
          (-(((t / Real.sqrt m : ℝ) : ℂ) ^ 2 / 2)) by push_cast; ring]
        exact (hcf_diff (t / Real.sqrt m)).trans_eq (by rw [abs_of_pos (div_pos ht_pos hsqrtm_pos)])
      have hsum_le : ‖(charFun ν (t / Real.sqrt m)) ^ m - Complex.exp (-(t ^ 2 / 2))‖ ≤
          (m : ℝ) * Real.exp (-(t ^ 2 / 8)) * (Ks * (t / Real.sqrt m) ^ (s + 1)) :=
        htele.trans ((Finset.sum_le_sum fun k hk ↦ mul_le_mul (herase_le k hk) (hdiff_k k hk)
          (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
      have hpow_m : (m : ℝ) / (Real.sqrt m) ^ (s + 1) = rate := by
        rw [hrate_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
          show (m : ℝ) / (m : ℝ) ^ ((1 / 2 : ℝ) * ((s + 1 : ℕ) : ℝ)) =
            (m : ℝ) ^ (1 : ℝ) / (m : ℝ) ^ ((1 / 2 : ℝ) * ((s + 1 : ℕ) : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_sub hm_pos]
        congr 1; push_cast; ring
      have hquot1 : ‖(charFun ν (t / Real.sqrt m)) ^ m - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
          Ks * rate * (t ^ s * Real.exp (-(t ^ 2 / 8))) := by
        rw [div_le_iff₀ ht_pos]; refine hsum_le.trans_eq ?_
        rw [div_pow, show (m : ℝ) * Real.exp (-(t ^ 2 / 8)) *
              (Ks * (t ^ (s + 1) / (Real.sqrt m) ^ (s + 1))) =
            Ks * ((m : ℝ) / (Real.sqrt m) ^ (s + 1)) * (t ^ (s + 1) * Real.exp (-(t ^ 2 / 8))) by
              ring, hpow_m, pow_succ]; ring
      dsimp [g_dom]; linarith [show 0 ≤ 2 * Real.exp (-β * (m : ℝ)) / c₀ by positivity]
    · have hu_ge : c₀ ≤ |t / Real.sqrt m| := by
        rw [abs_of_pos (div_pos ht_pos hsqrtm_pos), le_div_iff₀ hsqrtm_pos]; exact hhigh.le
      have hmod1 : ‖(charFun ν (t / Real.sqrt m)) ^ m‖ ≤ Real.exp (-β * (m : ℝ)) := by
        rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hcf_high _ hu_ge) m).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hmod2 : ‖Complex.exp (-(t ^ 2 / 2))‖ ≤ Real.exp (-β * (m : ℝ)) := by
        rw [show -((t : ℂ) ^ 2 / 2) = (((-(t ^ 2 / 2)) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have ht2 : c₀ ^ 2 * (m : ℝ) ≤ t ^ 2 := by
          have hmul := pow_le_pow_left₀ (by positivity) hhigh.le 2
          rwa [mul_pow, Real.sq_sqrt hm_pos.le] at hmul
        exact Real.exp_le_exp.mpr (by nlinarith)
      have ht_ge_c0 : c₀ ≤ t := by
        nlinarith [show (1 : ℝ) ≤ Real.sqrt m by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)]
      have hquot2 : ‖(charFun ν (t / Real.sqrt m)) ^ m - Complex.exp (-(t ^ 2 / 2))‖ / t ≤
          2 * Real.exp (-β * (m : ℝ)) / c₀ :=
        (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
          ((add_le_add hmod1 hmod2).trans_eq (by ring))) ht_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hc₀ ht_ge_c0)
      dsimp [g_dom]; linarith [show 0 ≤ Ks * rate * (t ^ s * Real.exp (-(t ^ 2 / 8))) by positivity]
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) (Set.Ioc 0 T) := by
    refine hg_cont.integrableOn_Ioc.mono'
      ((((measurable_charFun.sub (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]; exact hquot_le t ht
  have hint_le : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
      (Ks * (8 * (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) +
        2 * ((s - 1).factorial : ℝ) / (c₀ * β ^ (s - 1))) * rate := by
    have hmono : (∫ t in (0 : ℝ)..T, ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ / t) ≤
        ∫ t in (0 : ℝ)..T, g_dom t := by
      rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
      exact setIntegral_mono_on hint_Ioc hg_cont.integrableOn_Ioc measurableSet_Ioc hquot_le
    refine hmono.trans ?_; dsimp [g_dom]
    rw [intervalIntegral.integral_add
      (((by fun_prop : Continuous _).intervalIntegrable 0 T).const_mul _)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlow_int : (∫ t in (0 : ℝ)..T, t ^ s * Real.exp (-(t ^ 2 / 8))) ≤
        8 * (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) := by
      let h_maj : ℝ → ℝ := fun t ↦
        (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ) * (t * Real.exp (-(t ^ 2 / 16)))
      have hm1 : (∫ t in (0 : ℝ)..T, t ^ s * Real.exp (-(t ^ 2 / 8))) ≤
          ∫ t in (0 : ℝ)..T, h_maj t := by
        rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le]
        exact setIntegral_mono_on ((by fun_prop : Continuous _).integrableOn_Ioc)
          ((by fun_prop : Continuous h_maj).integrableOn_Ioc) measurableSet_Ioc
          fun t ht ↦ pow_mul_exp_neg_sq_div_eight_le s (by omega) t ht.1.le
      refine hm1.trans ?_; dsimp [h_maj]; rw [intervalIntegral.integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left (intervalIntegral_mul_exp_neg_sq_div_sixteen_le T)
        (by positivity : 0 ≤ (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ))]
    have hhigh_int : T * (2 * Real.exp (-β * (m : ℝ)) / c₀) ≤
        2 * ((s - 1).factorial : ℝ) / (c₀ * β ^ (s - 1)) * rate := by
      have hT_eq : T = (m : ℝ) ^ (s - 1) * rate := by
        rw [hrate_rpow]; dsimp [T]; rw [← Real.rpow_natCast, ← Real.rpow_add hm_pos]; congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
      have hexp_ge := nat_pow_div_factorial_le_exp (s - 1) (β * (m : ℝ)) (by positivity)
      have hm_exp_le : (m : ℝ) ^ (s - 1) * Real.exp (-β * (m : ℝ)) ≤
          ((s - 1).factorial : ℝ) / β ^ (s - 1) := by
        rw [mul_pow] at hexp_ge
        have hfac_pos : (0 : ℝ) < ((s - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h1 := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (-β * (m : ℝ)))
        rw [← Real.exp_add, show β * (m : ℝ) + -β * (m : ℝ) = 0 by ring, Real.exp_zero] at h1
        rw [le_div_iff₀ (pow_pos hβ _)]
        have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
        linarith [show β ^ (s - 1) * (m : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) *
            Real.exp (-β * (m : ℝ)) * ((s - 1).factorial : ℝ) =
            (m : ℝ) ^ (s - 1) * Real.exp (-β * (m : ℝ)) * β ^ (s - 1) by field_simp [hfac_pos.ne']]
      rw [hT_eq]
      exact (by ring : (m : ℝ) ^ (s - 1) * rate * (2 * Real.exp (-β * (m : ℝ)) / c₀) =
        (2 / c₀ * rate) * ((m : ℝ) ^ (s - 1) * Real.exp (-β * (m : ℝ)))).trans_le
        ((mul_le_mul_of_nonneg_left hm_exp_le (by positivity)).trans_eq (by ring))
    linarith [mul_le_mul_of_nonneg_left hlow_int (by positivity : 0 ≤ Ks * rate)]
  rw [normalApproxGap_le_iff]; intro t
  rw [show centeredMeanCdf p m (distStdDev p * t / Real.sqrt m) = cdf μS t by
    rw [centeredMeanCdf_eq_standardized_pi hσ hm t,
      Measure.cdf_map Qπ Sm hSm_meas.aemeasurable t]; rfl, stdNormalCdf_def]
  have hesseen := ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval μS hT_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr hint_Ioc) t
  have hinv_sqrt_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
  have htail_le : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) ≤ 24 / Real.pi * rate :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sqrt_le (by norm_num))
      (by positivity)).trans_eq (by dsimp [rate]; ring)
  exact (hesseen.trans (add_le_add (mul_le_mul_of_nonneg_left hint_le (by positivity))
    htail_le)).trans_eq (by dsimp [rate, T]; ring)

/-- Class-uniform higher-order Berry–Esseen inequality for moment-matched sub-Gaussian
distributions: for any integer `s ≥ 3`, sub-Gaussian constant `c > 0`, and standardized density
bound `M > 0`, there exists a constant `C₃ > 0` depending only on `(s, c, M)` such that every
`p ∈ MemMomentMatchedSubGaussianClass s c M` and every `m ≥ 1` satisfy
`normalApproxGap p m ≤ C₃ / (m : ℝ) ^ (((s : ℝ) - 1) / 2)`. -/
theorem normalApproxGap_le_of_memMomentMatchedSubGaussianClass
    (s : ℕ) {c M : ℝ} (hs : 3 ≤ s) (hc : 0 < c) (hM : 0 < M) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ {p : Measure ℝ}, MemMomentMatchedSubGaussianClass s c M p →
        ∀ {m : ℕ}, 1 ≤ m →
          normalApproxGap p m ≤ C₃ / (m : ℝ) ^ (((s : ℝ) - 1) / 2) := by
  let γ₃ : ℝ := max 1 ((c * Real.sqrt 3) ^ 3)
  have hγ₃_pos : 0 < γ₃ := lt_max_of_lt_left zero_lt_one
  let c₀ : ℝ := 3 / (8 * γ₃)
  have hc₀_pos : 0 < c₀ := by positivity
  let B4 : ℝ := max 4 (256 * c ^ 4)
  have hB4_ge : 4 ≤ B4 := le_max_left _ _
  let δ₀ : ℝ := (min (1 : ℝ) (1 / (16 * B4 * M * (Real.sqrt (2 * B4) + 2 / c₀)))) ^ 2 / (48 * B4)
  have hδ₀_pos : 0 < δ₀ := by
    have hmin_pos : 0 < min (1 : ℝ) (1 / (16 * B4 * M * (Real.sqrt (2 * B4) + 2 / c₀))) :=
      lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    dsimp [δ₀]; positivity
  let β : ℝ := min δ₀ (c₀ ^ 2 / 2)
  have hβ_pos : 0 < β := lt_min hδ₀_pos (by positivity)
  let Ks : ℝ := ((c * Real.sqrt ((s + 1 : ℕ) : ℝ)) ^ (s + 1) +
      (4 * Real.sqrt ((s + 1 : ℕ) : ℝ)) ^ (s + 1)) / ((s + 1).factorial : ℝ)
  have hKs_pos : 0 < Ks := by dsimp [Ks]; positivity
  let C₃_main : ℝ := 2 / Real.pi *
      (Ks * (8 * (16 : ℝ) ^ (s - 1) * ((s - 1).factorial : ℝ)) +
        2 * ((s - 1).factorial : ℝ) / (c₀ * β ^ (s - 1))) + 24 / Real.pi
  refine ⟨max 2 C₃_main, lt_max_of_lt_left zero_lt_two, fun {p} hp {m} hm ↦ ?_⟩
  have := hp.memSubGaussian.memFiniteTwo.isProb; have hσ := hp.stdDev_pos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one, Real.one_rpow, div_one]; rw [normalApproxGap_le_iff]; intro t
    refine (?_ : _ ≤ (2 : ℝ)).trans (le_max_left 2 C₃_main)
    rw [centeredMeanCdf_def, stdNormalCdf_def, abs_le]
    constructor <;> linarith [
      cdf_nonneg (centeredMeanLaw p 1) (distStdDev p * t / Real.sqrt (1 : ℕ)),
      cdf_le_one (centeredMeanLaw p 1) (distStdDev p * t / Real.sqrt (1 : ℕ)),
      cdf_nonneg (gaussianReal 0 1) t, cdf_le_one (gaussianReal 0 1) t]
  · let φ : ℝ → ℝ := fun x ↦ (x - distMean p) / distStdDev p
    have hφ_meas : Measurable φ := by fun_prop
    let ν : Measure ℝ := p.map φ
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
    have hν_rpow : ∀ k : ℕ, 2 ≤ k → Integrable (fun z : ℝ ↦ |z| ^ k) ν ∧
        ∫ z : ℝ, |z| ^ k ∂ν ≤ (c * Real.sqrt k) ^ k := fun k hk ↦ by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hrew : (fun x : ℝ ↦ |φ x| ^ k) =
          fun x : ℝ ↦ (distStdDev p ^ k)⁻¹ * |x - distMean p| ^ (k : ℝ) := by
        ext x; dsimp [φ]; rw [abs_div, abs_of_pos hσ, div_pow, div_eq_inv_mul, Real.rpow_natCast]
      have hint_ν : Integrable (fun z : ℝ ↦ |z| ^ k) ν := by
        dsimp only [ν]
        rw [integrable_map_measure (g := fun z : ℝ ↦ |z| ^ k) (by fun_prop) hφ_meas.aemeasurable,
          Function.comp_def, hrew]
        exact (hp.memSubGaussian.integrable_central_rpow (k : ℝ) hk_r).const_mul _
      have hnn := absCentralMoment_nonneg p (k : ℝ)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / (k : ℝ)))
        (hp.memSubGaussian.moment_growth (k : ℝ) hk_r) hk_pos.le
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast, mul_assoc, mul_pow] at hpow
      refine ⟨hint_ν, ?_⟩; dsimp only [ν]
      rw [integral_map hφ_meas.aemeasurable (f := fun z : ℝ ↦ |z| ^ k) (by fun_prop), hrew,
        integral_const_mul, ← absCentralMoment_def]
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
        (by rw [mul_pow, mul_pow]; field_simp [(pow_pos hσ k).ne'])
    obtain ⟨hν_int3, hν_mom3⟩ := hν_rpow 3 (by omega)
    obtain ⟨hν_int4_abs, hν_mom4_abs⟩ := hν_rpow 4 (by omega)
    obtain ⟨hν_int_s1, hν_mom_s1⟩ := hν_rpow (s + 1) (by omega)
    have hν_int1 : Integrable (fun z : ℝ ↦ z) ν := by
      simpa only [pow_one] using
        ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 1 ≤ 3) hν_int3
    have hν_int2 :=
      ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hν_int3
    have hν_int4 := ProbabilityTheory.integrable_pow_of_integrable_abs_pow le_rfl hν_int4_abs
    have hν_mom_eq : ∀ j : ℕ, 1 ≤ j → j ≤ s →
        ∫ z : ℝ, z ^ j ∂ν = ∫ z : ℝ, z ^ j ∂gaussianReal 0 1 := fun j hj1 hjs ↦ by
      dsimp only [ν]
      exact (integral_map hφ_meas.aemeasurable (f := fun z : ℝ ↦ z ^ j) (by fun_prop)).trans
        (hp.moment_match j hj1 hjs)
    have hν_mean : ∫ z : ℝ, z ∂ν = 0 := by
      have h1 := hν_mom_eq 1 le_rfl (by omega); simp only [pow_one] at h1
      exact h1.trans integral_id_gaussianReal
    have hg_sq1 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hν_var : ∫ z : ℝ, z ^ 2 ∂ν = 1 := (hν_mom_eq 2 (by omega) (by omega)).trans hg_sq1
    have hdiff4 : ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 4 ∂(ν.prod ν) ≤ B4 := by
      have hp4_1 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 4) (ν.prod ν) := hν_int4.comp_fst ν
      have hp4_2 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 4) (ν.prod ν) := hν_int4.comp_snd ν
      have hmaj4 : Integrable (fun q : ℝ × ℝ ↦ 8 * (q.1 ^ 4 + q.2 ^ 4)) (ν.prod ν) :=
        (hp4_1.add hp4_2).const_mul 8
      have hp_diff4 : Integrable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 4) (ν.prod ν) :=
        hmaj4.mono' (by fun_prop) (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sub_pow_four_le q.1 q.2)
      have hmono := integral_mono hp_diff4 hmaj4 fun q ↦ sub_pow_four_le q.1 q.2
      rw [integral_const_mul, integral_add hp4_1 hp4_2,
        show ∫ q : ℝ × ℝ, q.1 ^ 4 ∂(ν.prod ν) = ∫ z : ℝ, z ^ 4 ∂ν by
          simpa using integral_prod_mul (μ := ν) (ν := ν) (f := fun z ↦ z ^ 4) (g := fun _ ↦ 1),
        show ∫ q : ℝ × ℝ, q.2 ^ 4 ∂(ν.prod ν) = ∫ z : ℝ, z ^ 4 ∂ν by
          simpa using integral_prod_mul (μ := ν) (ν := ν) (f := fun _ ↦ 1) (g := fun z ↦ z ^ 4)]
        at hmono
      have hz4_le : ∫ z : ℝ, z ^ 4 ∂ν ≤ 16 * c ^ 4 := by
        rw [show (fun z : ℝ ↦ z ^ 4) = fun z : ℝ ↦ |z| ^ 4 by
          ext z; calc z ^ 4 = (z ^ 2) ^ 2 := by ring
            _ = (|z| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |z| ^ 4 := by ring]
        exact hν_mom4_abs.trans_eq
          (by rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring)
      exact (hmono.trans (by linarith)).trans (le_max_right 4 (256 * c ^ 4))
    have hcramer := uniform_cramer_bound_of_le_smul_volume hM hB4_ge hc₀_pos
      hν_int1 hν_int2 hν_int4 hν_mean hν_var hdiff4 hp.standardized_le_smul_volume
    obtain ⟨hg_int_s1_rpow, hg_mom_s1_rpow⟩ := gaussian_abs_rpow_integrable_and_le
      (s := ((s + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 2 ≤ s + 1))
    have hg_int_s1 : Integrable (fun z : ℝ ↦ |z| ^ (s + 1)) (gaussianReal 0 1) := by
      simpa only [Real.rpow_natCast] using hg_int_s1_rpow
    have hg_mom_s1 : ∫ z : ℝ, |z| ^ (s + 1) ∂gaussianReal 0 1 ≤
        (4 * Real.sqrt ((s + 1 : ℕ) : ℝ)) ^ (s + 1) := by
      have hnn : 0 ≤ ∫ z : ℝ, |z| ^ (((s + 1 : ℕ) : ℝ)) ∂gaussianReal 0 1 :=
        integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) _
      have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hg_mom_s1_rpow hs1_pos.le
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hs1_pos.ne', Real.rpow_one, Real.rpow_natCast]
        at hpow
      simpa only [Real.rpow_natCast] using hpow
    have hcf_diff : ∀ u : ℝ,
        ‖charFun ν u - Complex.exp (-(u ^ 2 / 2))‖ ≤ Ks * |u| ^ (s + 1) := fun u ↦ by
      have hpoly_eq : charFunTaylorPoly ν s u = charFunTaylorPoly (gaussianReal 0 1) s u := by
        rw [charFunTaylorPoly_def, charFunTaylorPoly_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [hν_mom_eq k (Nat.pos_of_ne_zero hk0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [show Complex.exp (-(u ^ 2 / 2)) = charFun (gaussianReal 0 1) u by
        rw [charFun_gaussianReal]; congr 1; simp,
        show charFun ν u - charFun (gaussianReal 0 1) u =
          (charFun ν u - charFunTaylorPoly ν s u) -
            (charFun (gaussianReal 0 1) u - charFunTaylorPoly (gaussianReal 0 1) s u) by
          rw [hpoly_eq]; ring]
      have hb1 := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := s) hν_int_s1 u
      have hb2 := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := s) hg_int_s1 u
      refine ((norm_sub_le _ _).trans (add_le_add hb1 hb2)).trans ?_
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (add_le_add hν_mom_s1 hg_mom_s1) (by positivity)).trans_eq
        (by dsimp [Ks]; ring)
    have hcf_low : ∀ u : ℝ, |u| ≤ c₀ → ‖charFun ν u‖ ≤ Real.exp (-(u ^ 2 / 4)) := fun u hu ↦ by
      have hfell := ProbabilityTheory.norm_charFun_le_exp_of_integral_eq_zero hν_int3 hν_mean u
      rw [hν_var, mul_one] at hfell; refine hfell.trans (Real.exp_le_exp.mpr ?_)
      have hρ3_le : ∫ z : ℝ, |z| ^ 3 ∂ν ≤ γ₃ := hν_mom3.trans (by
        simpa only [show ((3 : ℕ) : ℝ) = 3 by norm_num] using
          le_max_right 1 ((c * Real.sqrt 3) ^ 3))
      have hub : (2 / 3 : ℝ) * |u| * (∫ z : ℝ, |z| ^ 3 ∂ν) ≤ 1 / 4 :=
        (by gcongr : (2 / 3 : ℝ) * |u| * (∫ z : ℝ, |z| ^ 3 ∂ν) ≤ (2 / 3 : ℝ) * c₀ * γ₃).trans_eq
          (by dsimp [c₀]; field_simp [hγ₃_pos.ne']; ring)
      have hcube : (2 / 3 : ℝ) * |u| ^ 3 * (∫ z : ℝ, |z| ^ 3 ∂ν) ≤ u ^ 2 / 4 := by
        rw [show |u| ^ 3 = u ^ 2 * |u| by rw [← sq_abs u]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hub (sq_nonneg u)]
      linarith
    have hcf_high : ∀ u : ℝ, c₀ ≤ |u| → ‖charFun ν u‖ ≤ Real.exp (-β) := fun u hu ↦
      (hcramer u hu).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
    exact (normalApproxGap_le_of_standardized_charFun_bounds hσ hs hm2 hKs_pos hc₀_pos hβ_pos
      (min_le_right _ _) hcf_diff hcf_low hcf_high).trans
      (div_le_div_of_nonneg_right (le_max_right 2 C₃_main) (Real.rpow_nonneg (Nat.cast_nonneg m) _))

/-! ### 3. Gaussian and Non-Gaussian Smooth Bimodal Inhabitants -/

private lemma gaussianReal_eq_map_std (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt v * z + μ) := by
  have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt v)
  have hv_nn : (.mk ((Real.sqrt v) ^ 2) (sq_nonneg _) : ℝ≥0) * 1 = v := by
    ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [mul_zero, hv_nn] at h1
  have h2 := gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) μ
  rw [zero_add] at h2; rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Every Gaussian distribution `gaussianReal μ v` belongs to `MemSubGaussianClass 4`. -/
theorem memSubGaussianClass_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemSubGaussianClass 4 (gaussianReal μ v) := by
  obtain ⟨hfin2, hmean, hstd⟩ := memFiniteMomentClass_two_gaussianReal μ v
  let ψ : ℝ → ℝ := fun z ↦ Real.sqrt v * z + μ
  have hψ_meas : Measurable ψ := by fun_prop
  refine ⟨hfin2, by norm_num, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hs_pos : 0 < s := by linarith
    have hrew : (fun z : ℝ ↦ |ψ z - μ| ^ s) = fun z : ℝ ↦ (Real.sqrt v) ^ s * |z| ^ s := by
      ext z; dsimp [ψ]; rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
    rw [hmean, gaussianReal_eq_map_std μ v, integrable_map_measure (g := fun x : ℝ ↦ |x - μ| ^ s)
      (((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable) hψ_meas.aemeasurable,
      Function.comp_def, hrew]
    exact (gaussian_abs_rpow_integrable_and_le hs).1.const_mul _
  · have hs_pos : 0 < s := by linarith
    have hrew : (fun z : ℝ ↦ |ψ z - μ| ^ s) = fun z : ℝ ↦ (Real.sqrt v) ^ s * |z| ^ s := by
      ext z; dsimp [ψ]; rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
    rw [absCentralMoment_def, hmean, hstd, gaussianReal_eq_map_std μ v,
      integral_map hψ_meas.aemeasurable (f := fun x : ℝ ↦ |x - μ| ^ s)
        (((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable),
      hrew, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) s)
        (integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) s),
      ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    nlinarith [(gaussian_abs_rpow_integrable_and_le hs).2, Real.sqrt_nonneg v]

/-- Every Gaussian distribution `gaussianReal μ v` belongs to `MemSubExponentialClass 4`. -/
theorem memSubExponentialClass_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemSubExponentialClass 4 (gaussianReal μ v) :=
  (memSubGaussianClass_gaussianReal μ v).toSubExponential

private lemma gaussianReal_le_smul_volume (μ : ℝ) {v : ℝ≥0} (hv : (1 / 4 : ℝ) ≤ (v : ℝ)) :
    gaussianReal μ v ≤ ENNReal.ofReal 1 • volume := by
  have hv_ne : v ≠ 0 := by intro h0; subst h0; simp at hv; linarith
  intro s; rw [gaussianReal_apply μ hv_ne s, smul_apply, smul_eq_mul]
  have hpdf_le : ∀ x : ℝ, gaussianPDF μ v x ≤ ENNReal.ofReal 1 := fun x ↦ by
    rw [gaussianPDF]; refine ENNReal.ofReal_le_ofReal ?_; rw [gaussianPDFReal_def]
    have hexp_le : Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
    have hinv_le : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three]))
    nlinarith [Real.exp_pos (-(x - μ) ^ 2 / (2 * (v : ℝ)))]
  exact (lintegral_mono hpdf_le).trans_eq (by simp [lintegral_const])

/-- Every non-degenerate Gaussian distribution `gaussianReal μ v` (`v > 0`) belongs to
`MemMomentMatchedSubGaussianClass s 4 1` for every order `s ≥ 3`. -/
theorem memMomentMatchedSubGaussianClass_gaussianReal {s : ℕ} (hs : 3 ≤ s) (μ : ℝ)
    {v : ℝ≥0} (hv : 0 < v) :
    MemMomentMatchedSubGaussianClass s 4 1 (gaussianReal μ v) := by
  obtain ⟨_, hmean, hstd⟩ := memFiniteMomentClass_two_gaussianReal μ v
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hstd_map : (gaussianReal μ v).map
      (fun x : ℝ ↦ (x - distMean (gaussianReal μ v)) / distStdDev (gaussianReal μ v)) =
        gaussianReal 0 1 := by
    rw [hmean, hstd, show (fun x : ℝ ↦ (x - μ) / Real.sqrt v) =
      (fun y : ℝ ↦ (Real.sqrt v)⁻¹ * y) ∘ (fun x : ℝ ↦ x + (-μ)) by
        ext x; simp [div_eq_inv_mul, sub_eq_add_neg],
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      add_neg_cancel, gaussianReal_map_const_mul, mul_zero]
    congr 2; ext; simp [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  refine ⟨hs, memSubGaussianClass_gaussianReal μ v, zero_lt_one,
    by rw [hstd]; exact Real.sqrt_pos.mpr hv_pos,
    by rw [hstd_map]; exact gaussianReal_le_smul_volume 0 (by norm_num), fun j _ _ ↦ ?_⟩
  have hm := integral_map (μ := gaussianReal μ v)
    (φ := fun x : ℝ ↦ (x - distMean (gaussianReal μ v)) / distStdDev (gaussianReal μ v))
    (by fun_prop) (f := fun z : ℝ ↦ z ^ j) (by fun_prop)
  rw [hstd_map] at hm; exact hm.symm

/-- Smooth bimodal Rademacher–Gaussian convolution law
$\frac{1}{2} \mathcal{N}(\sqrt{3/4}, 1/4) + \frac{1}{2} \mathcal{N}(-\sqrt{3/4}, 1/4)$, i.e. the
distribution of $\sqrt{3/4} R + \frac{1}{2} Z$ for independent Rademacher $R$ and standard normal
$Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def bimodalSmoothRademacher : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (Real.sqrt (3 / 4)) (1 / 4) +
    (1 / 2 : ℝ≥0∞) • gaussianReal (-Real.sqrt (3 / 4)) (1 / 4)

lemma bimodalSmoothRademacher_def :
    bimodalSmoothRademacher =
      (1 / 2 : ℝ≥0∞) • gaussianReal (Real.sqrt (3 / 4)) (1 / 4) +
        (1 / 2 : ℝ≥0∞) • gaussianReal (-Real.sqrt (3 / 4)) (1 / 4) := by
  rfl

/-- Non-vacuity witness for `MemMomentMatchedSubGaussianClass 3`: `bimodalSmoothRademacher` has
mean `0`, standard deviation `1`, bounded Lebesgue density `≤ 1`, matches the first three moments
of `gaussianReal 0 1`, and is distinct from every Gaussian distribution `gaussianReal μ v`. -/
theorem memMomentMatchedSubGaussianClass_bimodalSmoothRademacher :
    MemMomentMatchedSubGaussianClass 3 8 1 bimodalSmoothRademacher ∧
      distMean bimodalSmoothRademacher = 0 ∧
      distStdDev bimodalSmoothRademacher = 1 ∧
      ∀ (μ : ℝ) (v : ℝ≥0), bimodalSmoothRademacher ≠ gaussianReal μ v := by
  let a : ℝ := Real.sqrt (3 / 4); have ha_sq : a ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  let v₀ : ℝ≥0 := 1 / 4; have hv₀_coe : (v₀ : ℝ) = 1 / 4 := by norm_num [v₀]
  let μp : Measure ℝ := gaussianReal a v₀; let μm : Measure ℝ := gaussianReal (-a) v₀
  have hdef : bimodalSmoothRademacher = (1 / 2 : ℝ≥0∞) • μp + (1 / 2 : ℝ≥0∞) • μm :=
    bimodalSmoothRademacher_def
  have hprob : IsProbabilityMeasure bimodalSmoothRademacher := ⟨by
    rw [hdef, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    simp only [smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  have hint_mix : ∀ {f : ℝ → ℝ}, Integrable f μp → Integrable f μm →
      Integrable f bimodalSmoothRademacher ∧
        ∫ x, f x ∂bimodalSmoothRademacher =
          (1 / 2 : ℝ) * ∫ x, f x ∂μp + (1 / 2 : ℝ) * ∫ x, f x ∂μm := fun hp hm ↦ by
    have hsp : Integrable _ ((1 / 2 : ℝ≥0∞) • μp) := hp.smul_measure (by norm_num)
    have hsm : Integrable _ ((1 / 2 : ℝ≥0∞) • μm) := hm.smul_measure (by norm_num)
    refine ⟨by rw [hdef]; exact hsp.add_measure hsm, ?_⟩
    rw [hdef, integral_add_measure hsp hsm, integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_inv]
  obtain ⟨hfin_p, hmean_p, _⟩ := memFiniteMomentClass_two_gaussianReal a v₀
  obtain ⟨hfin_m, hmean_m, _⟩ := memFiniteMomentClass_two_gaussianReal (-a) v₀
  have hfin2 : MemFiniteMomentClass 2 bimodalSmoothRademacher :=
    ⟨hprob, by norm_num, (hint_mix hfin_p.integrable_abs_rpow hfin_m.integrable_abs_rpow).1⟩
  have hmean : distMean bimodalSmoothRademacher = 0 := by
    have hip : Integrable (fun x : ℝ ↦ x) μp := hfin_p.integrable_id
    have him : Integrable (fun x : ℝ ↦ x) μm := hfin_m.integrable_id
    rw [distMean_def, (hint_mix hip him).2, ← distMean_def, ← distMean_def, hmean_p, hmean_m]; ring
  have hsq_int_g (m : ℝ) : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v₀) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
  have hmom2 : ∫ x : ℝ, x ^ 2 ∂bimodalSmoothRademacher = 1 := by
    rw [(hint_mix (hsq_int_g a) (hsq_int_g (-a))).2,
      TauCeti.Probability.integral_sq_gaussianReal,
      TauCeti.Probability.integral_sq_gaussianReal, hv₀_coe, neg_sq, ha_sq]; norm_num
  have hstd : distStdDev bimodalSmoothRademacher = 1 := by
    have hvar1 : variance id bimodalSmoothRademacher = 1 := by
      rw [variance_eq_integral (hfin2.memLp_two_of_two_le le_rfl).aemeasurable]
      change ∫ x : ℝ, (x - ∫ y : ℝ, y ∂bimodalSmoothRademacher) ^ 2 ∂bimodalSmoothRademacher = 1
      rw [← distMean_def, hmean]; simpa using hmom2
    rw [distStdDev_def, hvar1, Real.sqrt_one]
  have hbound_comp {s : ℝ} (hs : 2 ≤ s) (m : ℝ) (hm_sq : m ^ 2 = 3 / 4) :
      Integrable (fun x : ℝ ↦ |x| ^ s) (gaussianReal m v₀) ∧
        ∫ x : ℝ, |x| ^ s ∂gaussianReal m v₀ ≤ (8 * Real.sqrt s) ^ s := by
    have hs_pos : 0 < s := by linarith
    have hc_int := (memSubGaussianClass_gaussianReal m v₀).integrable_central_rpow s hs
    obtain ⟨_, hm_mean, hm_std⟩ := memFiniteMomentClass_two_gaussianReal m v₀
    have hc_gr := (memSubGaussianClass_gaussianReal m v₀).moment_growth s hs
    rw [hm_mean] at hc_int
    rw [hm_std, hv₀_coe, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hc_gr
    have hc_val : ∫ x : ℝ, |x - m| ^ s ∂gaussianReal m v₀ ≤ (2 * Real.sqrt s) ^ s := by
      have hnn := absCentralMoment_nonneg (gaussianReal m v₀) s
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hc_gr hs_pos.le
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hs_pos.ne', Real.rpow_one,
        absCentralMoment_def, hm_mean] at hpow
      exact hpow.trans_eq (by ring_nf)
    have hm_s : |m| ^ s ≤ (Real.sqrt s) ^ s := Real.rpow_le_rpow (abs_nonneg m)
      (by rw [← Real.sqrt_sq_eq_abs, hm_sq]; exact Real.sqrt_le_sqrt (by linarith)) hs_pos.le
    have hdom : ∀ x : ℝ, |x| ^ s ≤ (2 : ℝ) ^ s * (|x - m| ^ s + |m| ^ s) := fun x ↦ by
      have htri : |x| ≤ 2 * max |x - m| |m| := by
        have h1 : |x| ≤ |x - m| + |m| := by simpa using abs_add_le (x - m) m
        rcases le_total |x - m| |m| with h | h <;> simp [h] <;> linarith
      refine (Real.rpow_le_rpow (abs_nonneg x) htri hs_pos.le).trans
        ((Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))).trans_le ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice |x - m| |m| with h | h <;> rw [h]
      · linarith [Real.rpow_nonneg (abs_nonneg m) s]
      · linarith [Real.rpow_nonneg (abs_nonneg (x - m)) s]
    have hmaj_m : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ s * (|x - m| ^ s + |m| ^ s))
        (gaussianReal m v₀) := (hc_int.add (integrable_const (|m| ^ s))).const_mul ((2 : ℝ) ^ s)
    have hint_x : Integrable (fun x : ℝ ↦ |x| ^ s) (gaussianReal m v₀) :=
      hmaj_m.mono'
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) s)]; exact hdom x)
    refine ⟨hint_x, ?_⟩
    have hmono := integral_mono hint_x hmaj_m hdom
    rw [integral_const_mul, integral_add hc_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at hmono
    have h1 : (Real.sqrt s) ^ s ≤ (2 * Real.sqrt s) ^ s :=
      Real.rpow_le_rpow (Real.sqrt_nonneg s) (by linarith [Real.sqrt_nonneg s]) hs_pos.le
    have h2_le_2s : (2 : ℝ) ≤ (2 : ℝ) ^ s :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h2 : (2 : ℝ) ^ s * ((2 * Real.sqrt s) ^ s + (2 * Real.sqrt s) ^ s) ≤
        (8 * Real.sqrt s) ^ s := by
      rw [show (2 * Real.sqrt s) ^ s + (2 * Real.sqrt s) ^ s = 2 * (2 * Real.sqrt s) ^ s by ring]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le_2s (by positivity))
        (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    exact hmono.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h2)
  have hsg : MemSubGaussianClass 8 bimodalSmoothRademacher := by
    refine ⟨hfin2, by norm_num, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simpa [hmean] using
        (hint_mix (hbound_comp hs a ha_sq).1 (hbound_comp hs (-a) (by rw [neg_sq, ha_sq])).1).1
    · have hs_pos : 0 < s := by linarith
      obtain ⟨hi_p, hb_p⟩ := hbound_comp hs a ha_sq
      obtain ⟨hi_m, hb_m⟩ := hbound_comp hs (-a) (by rw [neg_sq, ha_sq])
      rw [absCentralMoment_def, hmean, hstd, mul_one]; simp only [sub_zero]
      have htot : ∫ x : ℝ, |x| ^ s ∂bimodalSmoothRademacher ≤ (8 * Real.sqrt s) ^ s := by
        rw [(hint_mix hi_p hi_m).2]; linarith
      have hrpow := Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) s) htot (by positivity : 0 ≤ 1 / s)
      rwa [← Real.rpow_mul (by positivity : 0 ≤ 8 * Real.sqrt s),
        mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow
  have hmom3 : ∫ x : ℝ, x ^ 3 ∂bimodalSmoothRademacher = 0 := by
    have hp3 (m : ℝ) : Integrable (fun x : ℝ ↦ x ^ 3) (gaussianReal m v₀) := by
      have hLp := memLp_id_gaussianReal' (μ := m) (v := v₀) (3 : ℝ≥0∞) (ENNReal.natCast_ne_top 3)
      exact ((hLp.norm_rpow (by norm_num) (ENNReal.natCast_ne_top 3)).integrable le_rfl).mono'
        (by fun_prop) (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
    rw [(hint_mix (hp3 a) (hp3 (-a))).2]
    have hodd : ∫ x : ℝ, x ^ 3 ∂μm = -∫ x : ℝ, x ^ 3 ∂μp := by
      rw [show μm = μp.map (fun x : ℝ ↦ -x) from (gaussianReal_map_neg (μ := a) (v := v₀)).symm,
        integral_map (μ := μp) (φ := fun x : ℝ ↦ -x) measurable_neg.aemeasurable
          (f := fun x : ℝ ↦ x ^ 3) (by fun_prop)]
      simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) from fun x ↦ by ring]; exact integral_neg _
    linarith
  have hclass : MemMomentMatchedSubGaussianClass 3 8 1 bimodalSmoothRademacher := by
    refine ⟨le_rfl, hsg, zero_lt_one, by rw [hstd]; exact zero_lt_one, ?_, ?_⟩
    · rw [hmean, hstd]; simp only [sub_zero, div_one]; rw [Measure.map_id']; intro s
      rw [hdef, add_apply, smul_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hp_le := gaussianReal_le_smul_volume a (v := v₀) (by rw [hv₀_coe]) s
      have hm_le := gaussianReal_le_smul_volume (-a) (v := v₀) (by rw [hv₀_coe]) s
      rw [smul_apply, smul_eq_mul] at hp_le hm_le
      calc (1 / 2 : ℝ≥0∞) * μp s + (1 / 2 : ℝ≥0∞) * μm s
          ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal 1 * volume s) +
              (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal 1 * volume s) := by gcongr
        _ = ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) * (ENNReal.ofReal 1 * volume s) := by ring
        _ = ENNReal.ofReal 1 * volume s := by rw [ENNReal.add_halves, one_mul]
    · intro j hj1 hj3; rw [hmean, hstd]; simp only [sub_zero, div_one]; interval_cases j
      · simpa [pow_one, distMean_def] using hmean
      · rw [hmom2, TauCeti.Probability.integral_sq_gaussianReal]; simp
      · rw [hmom3]; simpa [centralMoment, integral_id_gaussianReal] using
          (TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1).symm
  refine ⟨hclass, hmean, hstd, fun μ v heq ↦ ?_⟩
  obtain ⟨_, hg_mean, hg_std⟩ := memFiniteMomentClass_two_gaussianReal μ v
  have hμ0 : μ = 0 := by have := congrArg distMean heq; rwa [hmean, hg_mean, eq_comm] at this
  have hv1 : v = 1 := by
    have := congrArg distStdDev heq
    rw [hstd, hg_std, eq_comm, Real.sqrt_eq_one] at this; exact NNReal.eq this
  subst hμ0; subst hv1
  have hcos_int (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun x : ℝ ↦ Real.cos (2 * x)) ν :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hcos_bi : ∫ x : ℝ, Real.cos (2 * x) ∂bimodalSmoothRademacher =
      Real.cos (2 * a) * Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    rw [(hint_mix (hcos_int μp) (hcos_int μm)).2]
    have hterm (m : ℝ) : ∫ x : ℝ, Real.cos (2 * x) ∂gaussianReal m v₀ =
        ∫ z : ℝ, Real.cos (z + 2 * m) ∂gaussianReal 0 1 := by
      have hsqrt_v0 : Real.sqrt v₀ = 1 / 2 := by
        rw [hv₀_coe, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [gaussianReal_eq_map_std m v₀, hsqrt_v0,
        integral_map (by fun_prop) (f := fun x : ℝ ↦ Real.cos (2 * x)) (by fun_prop)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ congrArg Real.cos (by ring))
    rw [hterm a, hterm (-a)]
    have hc_int (m : ℝ) : Integrable (fun z : ℝ ↦ Real.cos (z + 2 * m)) (gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop) 1
        (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hcomb : (1 / 2 : ℝ) * (∫ z, Real.cos (z + 2 * a) ∂gaussianReal 0 1) +
        (1 / 2 : ℝ) * (∫ z, Real.cos (z + 2 * (-a)) ∂gaussianReal 0 1) =
        ∫ z : ℝ, Real.cos (2 * a) * Real.cos (1 * z) ∂gaussianReal 0 1 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hc_int a).const_mul _) ((hc_int (-a)).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [one_mul, show z + 2 * (-a) = z - 2 * a by ring, Real.cos_add, Real.cos_sub]; ring
    rw [hcomb, integral_const_mul, TauCeti.Probability.integral_cos_gaussianReal]
  have h2a_cos_neg : Real.cos (2 * a) < 0 := by
    have h2a_sq : (2 * a) ^ 2 = 3 := by nlinarith [ha_sq]
    have h2a_pos : 0 ≤ 2 * a := by positivity
    have hpi0 := Real.pi_pos; have hpi := Real.pi_lt_d2
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith [Real.pi_gt_three])
  have hbi_neg : ∫ x : ℝ, Real.cos (2 * x) ∂bimodalSmoothRademacher < 0 := by
    rw [hcos_bi]; exact mul_neg_of_neg_of_pos h2a_cos_neg (Real.exp_pos _)
  have hg_pos : 0 < ∫ x : ℝ, Real.cos (2 * x) ∂gaussianReal 0 1 := by
    rw [TauCeti.Probability.integral_cos_gaussianReal]; exact Real.exp_pos _
  linarith [congrArg (fun ν : Measure ℝ ↦ ∫ x : ℝ, Real.cos (2 * x) ∂ν) heq]

end Papers.arxiv_2510_07867

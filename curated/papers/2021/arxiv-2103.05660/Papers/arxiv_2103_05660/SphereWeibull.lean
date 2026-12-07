module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Extreme Squared Coordinates on Euclidean Spheres and Random Matrix Expectations

Asymptotic distribution of the smallest squared coordinate of a uniform point on a high-dimensional
Euclidean sphere, orthogonal and radial invariance on spheres of arbitrary positive radius, a
uniform $O(1 / d^3)$ moment upper bound across all positive dimensions, and exact matrix expectation
identities for centered uncorrelated and scaled i.i.d. Gaussian random matrices.

## Main declarations

* `vecMinCoordSq`, `sphereMinCoordSq`,
  `sphereMinCoordSq_le_one_div`: minimum squared coordinate $\min_i v_i^2$ on
  $\mathbb{R}^d$ and on $S^{d-1}$, with nonnegativity, pigeonhole bound $\le 1 / d$, continuity, and
  measurability.
* `weibullHalfProbMeasure`, `scaledSphereMinProbMeasure`,
  `scaledGaussianMinProbMeasure`: probability laws for $\mathrm{Weibull}(1, 1/2)$
  (shape $1/2$, scale $1$), $(2 d^3 / \pi) S_{\min}$ on $S^{d-1}$, and $(2 d^2 / \pi) W_{\min}$
  under `stdGaussian`.
* `tendsto_scaledGaussianMinProbMeasure`,
  `integral_norm_sq_div_stdGaussian`,
  `variance_norm_sq_div_stdGaussian`,
  `tendsto_integral_sq_norm_sq_div_sub_one_stdGaussian`: Gaussian minimum weak
  limit and $\chi^2_d / d$ mean, variance, and $L^2$ concentration.
* `tendsto_scaledSphereMinProbMeasure`,
  `tendsto_scaledSphereMinProbMeasure_comap`,
  `tendsto_cdf_scaledSphereMinProbMeasure`: weak and CDF convergence of
  $(2 d^3 / \pi) S_{\min}$ to $\mathrm{Weibull}(1, 1/2)$.
* `uniformScaledSphereMeasure`, `rotMinCoordSq`,
  `map_rotMinCoordSq_uniformScaledSphereMeasure`,
  `tendsto_scaledRotSphereMinProbMeasure`,
  `exists_integral_sphereMinCoordSq_le`: orthogonal and radial invariance on
  $r \cdot S^{d-1}$, rotated Weibull convergence, and uniform $\mathbb{E}[S_{\min}] \le C / d^3$.
* `integral_mul_matrix_mul_of_uncorrelated`,
  `integral_mul_matrix_mul_transpose_of_uncorrelated`,
  `integral_mul_scaledGaussianMatrix`,
  `integral_mul_transpose_scaledGaussianMatrix`: expectations
  $\mathbb{E}[\varepsilon A \varepsilon] = \sigma^2 A^\top$ and
  $\mathbb{E}[\varepsilon B \varepsilon^\top] = \sigma^2 \mathrm{tr}(B) I_d$.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
* `supp.tex`, Section S2, Lemma S1 (Eqs. (S.1)–(S.4)).
* `supp.tex`, Section S2, Corollary S2 (Eq. (S.5)).
* `supp.tex`, Section S3, Proposition S1 (Eq. (S.9)).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2103_05660

open ProbabilityTheory

/-! ### 1. Minimum squared coordinate on the unit sphere and Weibull convergence -/

section SphereMinDefs

variable {d : ℕ} [NeZero d]

/-- The minimum squared coordinate $\min_i v_i^2$ of $v \in \mathbb{R}^d$ in positive dimension. -/
def vecMinCoordSq (v : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ (v i) ^ 2)

/-- Definitional unfolding of `vecMinCoordSq`. -/
theorem vecMinCoordSq_def (v : Fin d → ℝ) :
    vecMinCoordSq v = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ (v i) ^ 2) := by rfl

@[simp, grind =] theorem le_vecMinCoordSq_iff {v : Fin d → ℝ} {c : ℝ} :
    c ≤ vecMinCoordSq v ↔ ∀ i : Fin d, c ≤ (v i) ^ 2 := by simp [vecMinCoordSq_def]

@[simp, grind =] theorem lt_vecMinCoordSq_iff {v : Fin d → ℝ} {c : ℝ} :
    c < vecMinCoordSq v ↔ ∀ i : Fin d, c < (v i) ^ 2 := by simp [vecMinCoordSq_def]

/-- Each squared coordinate dominates `vecMinCoordSq`. -/
theorem vecMinCoordSq_le (v : Fin d → ℝ) (i : Fin d) : vecMinCoordSq v ≤ (v i) ^ 2 :=
  Finset.inf'_le (fun j : Fin d ↦ (v j) ^ 2) (Finset.mem_univ i)

/-- The minimum squared coordinate of any vector is nonnegative. -/
theorem vecMinCoordSq_nonneg (v : Fin d → ℝ) : 0 ≤ vecMinCoordSq v :=
  le_vecMinCoordSq_iff.mpr fun i ↦ sq_nonneg (v i)

@[simp, grind =] theorem vecMinCoordSq_zero : vecMinCoordSq (0 : Fin d → ℝ) = 0 :=
  le_antisymm (by simpa using vecMinCoordSq_le (0 : Fin d → ℝ) 0) (vecMinCoordSq_nonneg 0)

/-- Scaling a vector by $r \in \mathbb{R}$ scales `vecMinCoordSq` by $r^2$. -/
@[simp, grind =] theorem vecMinCoordSq_smul (r : ℝ) (v : Fin d → ℝ) :
    vecMinCoordSq (r • v) = r ^ 2 * vecMinCoordSq v := by
  apply le_antisymm
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin d ↦ (v j) ^ 2)
    calc vecMinCoordSq (r • v) ≤ ((r • v) i) ^ 2 := vecMinCoordSq_le (r • v) i
      _ = r ^ 2 * vecMinCoordSq v := by simp [mul_pow, ← hi, vecMinCoordSq_def]
  · rw [le_vecMinCoordSq_iff]
    exact fun i ↦ (mul_le_mul_of_nonneg_left (vecMinCoordSq_le v i) (sq_nonneg r)).trans_eq
      (by simp [mul_pow])

/-- Continuity of `vecMinCoordSq`. -/
@[fun_prop] theorem continuous_vecMinCoordSq : Continuous (vecMinCoordSq (d := d)) := by
  have h : (vecMinCoordSq (d := d)) =
      Finset.univ.inf' Finset.univ_nonempty (fun (i : Fin d) (v : Fin d → ℝ) ↦ (v i) ^ 2) := by
    ext v; simp [vecMinCoordSq_def]
  rw [h]
  exact Continuous.finset_inf' Finset.univ_nonempty fun i _ ↦ (continuous_apply i).pow 2

/-- Measurability of `vecMinCoordSq`. -/
@[fun_prop] theorem measurable_vecMinCoordSq : Measurable (vecMinCoordSq (d := d)) :=
  continuous_vecMinCoordSq.measurable

private lemma continuous_euclidMinCoordSq :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ vecMinCoordSq (fun i ↦ z i)) :=
  continuous_vecMinCoordSq.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

private lemma measurable_euclidMinCoordSq :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ vecMinCoordSq (fun i ↦ z i)) :=
  continuous_euclidMinCoordSq.measurable

/-- The minimum squared coordinate $S_{\min}(u) = \min_i u_i^2$ of $u \in S^{d-1}$. -/
def sphereMinCoordSq (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  vecMinCoordSq (fun i ↦ u.1 i)

/-- Definitional unfolding of `sphereMinCoordSq`. -/
theorem sphereMinCoordSq_def (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereMinCoordSq u = vecMinCoordSq (fun i ↦ u.1 i) := by rfl

/-- Nonnegativity of `sphereMinCoordSq`. -/
theorem sphereMinCoordSq_nonneg (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ sphereMinCoordSq u := vecMinCoordSq_nonneg _

/-- Each squared coordinate on the unit sphere dominates `sphereMinCoordSq`. -/
theorem sphereMinCoordSq_le (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin d) :
    sphereMinCoordSq u ≤ (u.1 i) ^ 2 := vecMinCoordSq_le _ i

/-- Pigeonhole upper bound on the unit sphere: $\min_i u_i^2 \le 1 / d$. -/
theorem sphereMinCoordSq_le_one_div (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereMinCoordSq u ≤ 1 / (d : ℝ) := by
  rw [le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos d))]
  calc (d : ℝ) * sphereMinCoordSq u = ∑ _i : Fin d, sphereMinCoordSq u := by simp
    _ ≤ ∑ i : Fin d, (u.1 i) ^ 2 := Finset.sum_le_sum fun i _ ↦ sphereMinCoordSq_le u i
    _ = ‖u.1‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq u.1).symm
    _ = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]

/-- Continuity of `sphereMinCoordSq` on the unit sphere. -/
@[fun_prop] theorem continuous_sphereMinCoordSq : Continuous (sphereMinCoordSq (d := d)) :=
  continuous_euclidMinCoordSq.comp continuous_subtype_val

/-- Measurability of `sphereMinCoordSq` on the unit sphere. -/
@[fun_prop] theorem measurable_sphereMinCoordSq : Measurable (sphereMinCoordSq (d := d)) :=
  continuous_sphereMinCoordSq.measurable

end SphereMinDefs

section WeibullAndLaws

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by simpa using congrArg (fun x ↦ x 0) h⟩⟩

private lemma ae_norm_sq_pos_stdGaussian (d : ℕ) [NeZero d] :
    ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)), 0 < ‖z‖ ^ 2 := by
  have h := ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr (NeZero.pos d))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [← hfin, ← stdGaussian_map_norm_sq] at h
  exact ae_of_ae_map (by fun_prop) h

/-- The Weibull probability measure on $\mathbb{R}$ with shape $1/2$ and scale $1$, having
cumulative distribution function $\mathbf{1}_{(0, \infty)}(x) (1 - e^{-\sqrt{x}})$. -/
def weibullHalfProbMeasure : ProbabilityMeasure ℝ :=
  ⟨weibullMeasure (1 / 2) 1, isProbabilityMeasure_weibullMeasure (by norm_num) one_pos⟩

/-- Definitional unfolding of `weibullHalfProbMeasure`. -/
theorem weibullHalfProbMeasure_def :
    weibullHalfProbMeasure =
      ⟨weibullMeasure (1 / 2) 1, isProbabilityMeasure_weibullMeasure (by norm_num) one_pos⟩ := by
  rfl

@[simp, grind =] theorem coe_weibullHalfProbMeasure :
    (weibullHalfProbMeasure : Measure ℝ) = weibullMeasure (1 / 2) 1 := by rfl

/-- `weibullHalfProbMeasure` is atomless. -/
instance instNullSingletonClassWeibullHalfProbMeasure :
    NullSingletonClass (weibullHalfProbMeasure : Measure ℝ) := by
  rw [coe_weibullHalfProbMeasure, weibullMeasure_def]; infer_instance

/-- Closed-form cumulative distribution function of `weibullHalfProbMeasure`. -/
theorem cdf_weibullHalfProbMeasure (x : ℝ) :
    cdf (weibullHalfProbMeasure : Measure ℝ) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-Real.sqrt x) := by
  rw [coe_weibullHalfProbMeasure, cdf_weibullMeasure_eq (by norm_num) one_pos x]
  split_ifs <;> simp [Real.sqrt_eq_rpow]

/-- The law of $(2 d^3 / \pi) S_{\min}(U)$ for $U \sim \mathrm{Unif}(S^{d-1})$. -/
def scaledSphereMinProbMeasure (d : ℕ) [NeZero d] : ProbabilityMeasure ℝ :=
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  ⟨(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun u ↦ (2 * (d : ℝ) ^ 3 / Real.pi) * sphereMinCoordSq u),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- Definitional unfolding of `scaledSphereMinProbMeasure` on underlying measures. -/
theorem scaledSphereMinProbMeasure_def (d : ℕ) [NeZero d] :
    (scaledSphereMinProbMeasure d : Measure ℝ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ (2 * (d : ℝ) ^ 3 / Real.pi) * sphereMinCoordSq u) := by rfl

@[simp] theorem coe_scaledSphereMinProbMeasure (d : ℕ) [NeZero d] :
    (scaledSphereMinProbMeasure d : Measure ℝ) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ (2 * (d : ℝ) ^ 3 / Real.pi) * sphereMinCoordSq u) := by rfl

/-- The law of $(2 d^2 / \pi) \min_i Z_i^2$ for $Z \sim N(0, I_d)$. -/
def scaledGaussianMinProbMeasure (d : ℕ) [NeZero d] : ProbabilityMeasure ℝ :=
  ⟨(stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_euclidMinCoordSq).aemeasurable).mpr inferInstance⟩

/-- Definitional unfolding of `scaledGaussianMinProbMeasure` on underlying measures. -/
theorem scaledGaussianMinProbMeasure_def (d : ℕ) [NeZero d] :
    (scaledGaussianMinProbMeasure d : Measure ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i)) := by rfl

@[simp] theorem coe_scaledGaussianMinProbMeasure (d : ℕ) [NeZero d] :
    (scaledGaussianMinProbMeasure d : Measure ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i)) := by rfl

end WeibullAndLaws

section GaussianSqueezeAndWeakLimit

/-- Two-sided small-ball estimate for $Z_1^2 \sim \chi^2_1$: for $t \ge 0$,
$(2 / \sqrt{2 \pi}) \sqrt{t}\, e^{-t/2} \le \mathbb{P}(Z_1^2 \le t) \le
(2 / \sqrt{2 \pi}) \sqrt{t}$. -/
theorem gaussianReal_sq_le_bounds {t : ℝ} (ht : 0 ≤ t) :
    (2 / √(2 * Real.pi)) * √t * Real.exp (-t / 2) ≤
        (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t} ∧
      (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t} ≤ (2 / √(2 * Real.pi)) * √t := by
  have hset : {y : ℝ | y ^ 2 ≤ t} = Icc (-√t) √t := by
    ext y; simp only [mem_ofPred_eq, mem_Icc]
    exact ⟨fun hy ↦ abs_le.mp (Real.abs_le_sqrt hy),
      fun hy ↦ by rw [← Real.sq_sqrt ht]; exact sq_le_sq' hy.1 hy.2⟩
  have hmeas : (gaussianReal 0 1).real (Icc (-√t) √t) =
      ∫ y in Icc (-√t) √t, gaussianPDFReal 0 1 y := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun y _ ↦ gaussianPDFReal_nonneg 0 1 y)]
  have hvol : volume.real (Icc (-√t) √t) = 2 * √t := by
    rw [Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg t])]; ring
  have hpdf (y : ℝ) : gaussianPDFReal 0 1 y = (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp [neg_div]
  rw [hset, hmeas]
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Icc (-√t) √t) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ ↦ c) (Icc (-√t) √t) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨?_, ?_⟩
  · calc (2 / √(2 * Real.pi)) * √t * Real.exp (-t / 2)
        = ∫ _y in Icc (-√t) √t, (√(2 * Real.pi))⁻¹ * Real.exp (-t / 2) := by
          rw [setIntegral_const, smul_eq_mul, hvol]; ring
      _ ≤ ∫ y in Icc (-√t) √t, gaussianPDFReal 0 1 y :=
          setIntegral_mono_on (hconst _) hint measurableSet_Icc fun y hy ↦ by
            have hysq : y ^ 2 ≤ t := by rw [← Real.sq_sqrt ht]; exact sq_le_sq' hy.1 hy.2
            rw [hpdf y]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · calc ∫ y in Icc (-√t) √t, gaussianPDFReal 0 1 y
        ≤ ∫ _y in Icc (-√t) √t, (√(2 * Real.pi))⁻¹ :=
          setIntegral_mono_on hint (hconst _) measurableSet_Icc fun y _ ↦ by
            rw [hpdf y]
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
      _ = (2 / √(2 * Real.pi)) * √t := by rw [setIntegral_const, smul_eq_mul, hvol]; ring

private lemma tendsto_one_sub_div_pow_exp {c : ℕ → ℝ} {L : ℝ} (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 - c n / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-L))) := by
  let g : ℝ → ℝ := fun h ↦ if h = 0 then 1 else Real.log (1 + h) / h
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hg_ne : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    refine hderiv.congr' (eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) ↦ ?_)
    simp [g, hh, Real.log_one, smul_eq_mul, div_eq_inv_mul]
  have hg_lim : Tendsto g (𝓝 0) (𝓝 1) := by
    rw [tendsto_def]; intro s hs
    have h1 : g ⁻¹' s ∈ 𝓝[≠] 0 := hg_ne hs
    rw [mem_nhdsWithin_iff_eventually] at h1
    filter_upwards [h1] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simpa [g] using mem_of_mem_nhds hs
    · exact hx hx0
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ ↦ -c n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hc.neg.mul hinv_nat
  have hexp_arg : Tendsto (fun n : ℕ ↦ -c n * g (-c n / (n : ℝ))) atTop (𝓝 (-L)) := by
    simpa using hc.neg.mul (hg_lim.comp hu)
  refine ((Real.continuous_exp.tendsto (-L)).comp hexp_arg).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hu.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
    with n hn hu_gt
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [neg_div] at hu_gt
  have hpos : 0 < 1 - c n / (n : ℝ) := by linarith
  have hlog : Real.log (1 + -c n / (n : ℝ)) = (-c n / (n : ℝ)) * g (-c n / (n : ℝ)) := by
    by_cases h0 : -c n / (n : ℝ) = 0 <;> simp [g, h0, mul_div_cancel₀]
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos,
    show 1 - c n / (n : ℝ) = 1 + -c n / (n : ℝ) by ring, hlog]
  congr 1; field_simp

private lemma scaledGaussianMin_map_pi_eq (d : ℕ) [NeZero d] :
    (scaledGaussianMinProbMeasure d : Measure ℝ) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun v : Fin d → ℝ ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq v) := by
  rw [coe_scaledGaussianMinProbMeasure, ← map_pi_eq_stdGaussian,
    Measure.map_map
      (g := fun z : EuclideanSpace ℝ (Fin d) ↦
        (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i))
      (f := WithLp.toLp 2)
      (measurable_const.mul measurable_euclidMinCoordSq)
      (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  rfl

private lemma cdf_scaledGaussianMinProbMeasure_of_pos (d : ℕ) [NeZero d] {x : ℝ} (hx : 0 < x) :
    cdf (scaledGaussianMinProbMeasure d : Measure ℝ) x =
      1 - (1 - (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ Real.pi * x / (2 * (d : ℝ) ^ 2)}) ^ d := by
  set t : ℝ := Real.pi * x / (2 * (d : ℝ) ^ 2)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc_pos : 0 < 2 * (d : ℝ) ^ 2 / Real.pi := by positivity
  rw [scaledGaussianMin_map_pi_eq,
    Measure.cdf_map _ _ (measurable_vecMinCoordSq.const_mul _).aemeasurable]
  have hxt : x / (2 * (d : ℝ) ^ 2 / Real.pi) = t := by dsimp [t]; field_simp
  have hpre : ((fun v : Fin d → ℝ ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq v) ⁻¹' Iic x) =
      (Set.univ.pi fun _ : Fin d ↦ {y : ℝ | y ^ 2 ≤ t}ᶜ)ᶜ := by
    ext v
    simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_univ_pi, not_forall, not_not,
      mem_ofPred_eq, ← le_div_iff₀' hc_pos, hxt]
    constructor
    · intro hv
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin d ↦ (v j) ^ 2)
      exact ⟨i, by rw [← hi, ← vecMinCoordSq_def]; exact hv⟩
    · exact fun ⟨i, hi⟩ ↦ (vecMinCoordSq_le v i).trans hi
  have hm_set : MeasurableSet {y : ℝ | y ^ 2 ≤ t} :=
    measurableSet_le (measurable_id.pow_const 2) measurable_const
  rw [hpre, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ hm_set.compl),
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp [← measureReal_def, probReal_compl_eq_one_sub hm_set]

private lemma cdf_scaledGaussianMinProbMeasure_of_nonpos (d : ℕ) [NeZero d] {x : ℝ} (hx : x ≤ 0) :
    cdf (scaledGaussianMinProbMeasure d : Measure ℝ) x = 0 := by
  let μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rw [scaledGaussianMin_map_pi_eq,
    Measure.cdf_map _ _ (measurable_vecMinCoordSq.const_mul _).aemeasurable]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc_pos : 0 < 2 * (d : ℝ) ^ 2 / Real.pi := by positivity
  have hsub : ((fun v : Fin d → ℝ ↦ (2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq v) ⁻¹' Iic x) ⊆
      ⋃ i : Fin d, (fun v : Fin d → ℝ ↦ v i) ⁻¹' {0} := fun v hv ↦ by
    have hv0 : vecMinCoordSq v ≤ 0 := nonpos_of_mul_nonpos_right (hv.trans hx) hc_pos
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin d ↦ (v j) ^ 2)
    exact mem_iUnion.mpr ⟨i, sq_eq_zero_iff.mp
      (le_antisymm (by rwa [← hi, ← vecMinCoordSq_def]) (sq_nonneg _))⟩
  have hnull : μ_pi (⋃ i : Fin d, (fun v : Fin d → ℝ ↦ v i) ⁻¹' {0}) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    refine measure_iUnion_null fun i ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0),
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq]
    exact measure_singleton 0
  rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin d))`, $(2 d^2 / \pi) \min_i Z_i^2$ converges weakly
as $d \to \infty$ to $\mathrm{Weibull}(1, 1/2)$. -/
theorem tendsto_scaledGaussianMinProbMeasure :
    Tendsto (fun n : ℕ ↦ scaledGaussianMinProbMeasure (n + 1)) atTop
      (𝓝 weibullHalfProbMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro x
  rw [cdf_weibullHalfProbMeasure]
  split_ifs with hx
  · simp_rw [cdf_scaledGaussianMinProbMeasure_of_nonpos _ hx]; exact tendsto_const_nhds
  · have hx_pos : 0 < x := not_le.mp hx
    let t : ℕ → ℝ := fun d ↦ Real.pi * x / (2 * (d : ℝ) ^ 2)
    let p : ℕ → ℝ := fun d ↦ (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t d}
    have hsimp_sqrt (d : ℕ) [NeZero d] : (2 / √(2 * Real.pi)) * √(t d) = √x / (d : ℝ) := by
      have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity : 0 ≤ t d), Real.sq_sqrt hx_pos.le]
      dsimp [t]; field_simp
    have hinv_nat : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht_zero : Tendsto t atTop (𝓝 0) := by
      have h0 : Tendsto (fun d : ℕ ↦ (Real.pi * x / 2) * (((d : ℝ))⁻¹ ^ 2)) atTop (𝓝 0) := by
        simpa using (hinv_nat.pow 2).const_mul (Real.pi * x / 2)
      exact h0.congr fun d ↦ by dsimp [t]; ring
    have hc_low : Tendsto (fun d : ℕ ↦ √x * Real.exp (-t d / 2)) atTop (𝓝 √x) := by
      have harg : Tendsto (fun d : ℕ ↦ -t d / 2) atTop (𝓝 0) := by
        simpa using ht_zero.neg.div_const 2
      simpa using ((Real.continuous_exp.tendsto 0).comp harg).const_mul √x
    have hpow : Tendsto (fun n : ℕ ↦ (1 - p (n + 1)) ^ (n + 1)) atTop (𝓝 (Real.exp (-√x))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((tendsto_one_sub_div_pow_exp tendsto_const_nhds).comp (tendsto_add_atTop_nat 1))
        ((tendsto_one_sub_div_pow_exp hc_low).comp (tendsto_add_atTop_nat 1)) ?_ ?_
      · have hsmall : Tendsto (fun n : ℕ ↦ √x * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa using (hinv_nat.comp (tendsto_add_atTop_nat 1)).const_mul √x
        filter_upwards [hsmall.eventually (gt_mem_nhds one_pos)] with n hn
        have hlt1 : √x / ((n + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_eq_mul_inv]; exact le_of_lt hn
        have hb := (gaussianReal_sq_le_bounds (by positivity : 0 ≤ t (n + 1))).2
        rw [hsimp_sqrt (n + 1)] at hb
        exact pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
      · refine Eventually.of_forall fun n ↦ ?_
        have hp_le : p (n + 1) ≤ 1 := measureReal_le_one
        have hb := (gaussianReal_sq_le_bounds (by positivity : 0 ≤ t (n + 1))).1
        rw [hsimp_sqrt (n + 1), show √x / ((n + 1 : ℕ) : ℝ) * Real.exp (-t (n + 1) / 2) =
          (√x * Real.exp (-t (n + 1) / 2)) / ((n + 1 : ℕ) : ℝ) by ring] at hb
        exact pow_le_pow_left₀ (by dsimp [p] at hp_le; linarith) (by dsimp [p]; linarith) (n + 1)
    simp_rw [cdf_scaledGaussianMinProbMeasure_of_pos _ hx_pos]
    exact tendsto_const_nhds.sub hpow

/-- Convergence in distribution of $(2 d^2 / \pi) \min_i Z_i^2$ under `stdGaussian` to
`weibullHalfProbMeasure`. -/
theorem tendstoInDistribution_scaledGaussianMin :
    TendstoInDistribution
      (fun (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) ↦
        (2 * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i))
      atTop id
      (fun n ↦ stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
      (weibullHalfProbMeasure : Measure ℝ) where
  forall_aemeasurable _ := (measurable_const.mul measurable_euclidMinCoordSq).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    rw [show (⟨(weibullHalfProbMeasure : Measure ℝ).map id, inferInstance⟩ :
        ProbabilityMeasure ℝ) = weibullHalfProbMeasure from
      ProbabilityMeasure.toMeasure_injective Measure.map_id]
    exact tendsto_scaledGaussianMinProbMeasure.congr fun _ ↦
      ProbabilityMeasure.toMeasure_injective rfl

end GaussianSqueezeAndWeakLimit

section ChiSquaredConcentrationAndSphereLimit

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin d))` ($d \ge 1$), $\mathbb{E}[\|Z\|^2 / d] = 1$. -/
theorem integral_norm_sq_div_stdGaussian (d : ℕ) [NeZero d] :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 / (d : ℝ)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ y, y / (d : ℝ) ∂μ)
    (stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d)))
  rw [integral_map (by fun_prop) (by fun_prop), finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h, integral_div, integral_id_chiSquaredMeasure (Nat.cast_nonneg d),
    div_self (Nat.cast_ne_zero.mpr (NeZero.ne d))]

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin d))` ($d \ge 1$),
$\mathrm{Var}(\|Z\|^2 / d) = 2 / d$. -/
theorem variance_norm_sq_div_stdGaussian (d : ℕ) [NeZero d] :
    Var[fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / (d : ℝ);
      stdGaussian (EuclideanSpace ℝ (Fin d))] = 2 / (d : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / (d : ℝ)) =
      fun z ↦ (d : ℝ)⁻¹ * (id ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) z := by
    funext z; simp [div_eq_inv_mul]
  rw [hfn, variance_const_mul, ← variance_map aemeasurable_id (by fun_prop),
    stdGaussian_map_norm_sq, finrank_euclideanSpace, Fintype.card_fin,
    variance_id_chiSquaredMeasure (Nat.cast_nonneg d)]
  field_simp

/-- The variance of $\|Z\|^2 / d$ under `stdGaussian` tends to $0$ as $d \to \infty$. -/
theorem tendsto_variance_norm_sq_div_stdGaussian :
    Tendsto (fun n : ℕ ↦
      Var[fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ);
        stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))]) atTop (𝓝 0) := by
  simp_rw [variance_norm_sq_div_stdGaussian, div_eq_mul_inv]
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (2 : ℝ)

/-- Mean-square deviation identity $\mathbb{E}[(\|Z\|^2 / d - 1)^2] = 2 / d$ under `stdGaussian`. -/
theorem integral_sq_norm_sq_div_sub_one_stdGaussian (d : ℕ) [NeZero d] :
    ∫ z : EuclideanSpace ℝ (Fin d), (‖z‖ ^ 2 / (d : ℝ) - 1) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 / (d : ℝ) := by
  have hvar := variance_norm_sq_div_stdGaussian d
  rwa [variance_eq_integral (by fun_prop), integral_norm_sq_div_stdGaussian] at hvar

/-- $L^2$ convergence of $\|Z\|^2 / d$ to $1$ under `stdGaussian` as $d \to \infty$. -/
theorem tendsto_integral_sq_norm_sq_div_sub_one_stdGaussian :
    Tendsto (fun n : ℕ ↦
      ∫ z : EuclideanSpace ℝ (Fin (n + 1)), (‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) atTop (𝓝 0) := by
  have h := tendsto_variance_norm_sq_div_stdGaussian
  simp_rw [variance_norm_sq_div_stdGaussian] at h
  simp_rw [integral_sq_norm_sq_div_sub_one_stdGaussian]
  exact h

private lemma tendsto_measureReal_abs_norm_sq_div_sub_one_ge {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).real
        {z : EuclideanSpace ℝ (Fin (n + 1)) | δ ≤ |‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1|})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (∫ z : EuclideanSpace ℝ (Fin (n + 1)), (‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) / δ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_integral_sq_norm_sq_div_sub_one_stdGaussian.div_const (δ ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
  set μ := stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ (‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1) ^ 2
  have hg_int : Integrable g μ := by
    by_contra hnot
    have h0 : ∫ z, g z ∂μ = 0 := integral_undef hnot
    rw [integral_sq_norm_sq_div_sub_one_stdGaussian] at h0
    exact (by positivity : (0 : ℝ) < 2 / ((n + 1 : ℕ) : ℝ)).ne' h0
  have hsub : {z | δ ≤ |‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1|} ⊆ {z | δ ^ 2 ≤ g z} := fun z hz ↦ by
    dsimp [g]
    rw [← sq_abs (‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ) - 1)]
    exact pow_le_pow_left₀ hδ.le hz 2
  rw [le_div_iff₀' (pow_pos hδ 2)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _) hg_int (δ ^ 2))

private lemma scaledSphereMinProbMeasure_eq_map_ratio (d : ℕ) [NeZero d] :
    (scaledSphereMinProbMeasure d : Measure ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          ((2 * (d : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i)) /
            (‖z‖ ^ 2 / (d : ℝ))) := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [coe_scaledSphereMinProbMeasure, ← stdGaussian_map_sphereDirection e,
    Measure.map_map (by fun_prop) (measurable_sphereDirection e)]
  refine Measure.map_congr ((ae_norm_sq_pos_stdGaussian d).mono fun z hz ↦ ?_)
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [Function.comp_apply, sphereMinCoordSq_def, coe_sphereDirection_of_ne_zero e hz_ne,
    NormedSpace.normalize]
  have hcoord : (fun i : Fin d ↦ (‖z‖⁻¹ • z) i) = ‖z‖⁻¹ • fun i : Fin d ↦ z i := rfl
  rw [hcoord, vecMinCoordSq_smul, inv_pow]
  field_simp

/-- Rescaled minimum squared coordinate $(2 d^3 / \pi) \min_i U_i^2$ of
$U \sim \mathrm{Unif}(S^{d-1})$ converges weakly to $\mathrm{Weibull}(1, 1/2)$ as $d \to \infty$. -/
theorem tendsto_scaledSphereMinProbMeasure :
    Tendsto (fun n : ℕ ↦ scaledSphereMinProbMeasure (n + 1)) atTop
      (𝓝 weibullHalfProbMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf]
  intro x
  have hF_cont (z : ℝ) : ContinuousAt (cdf (weibullHalfProbMeasure : Measure ℝ)) z :=
    (Measure.continuous_cdf_of_noAtoms (weibullHalfProbMeasure : Measure ℝ)).continuousAt
  have hX_cdf (y : ℝ) : Tendsto
      (fun n : ℕ ↦ cdf (scaledGaussianMinProbMeasure (n + 1) : Measure ℝ) y) atTop
      (𝓝 (cdf (weibullHalfProbMeasure : Measure ℝ) y)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_cdf.mp tendsto_scaledGaussianMinProbMeasure) y
  let X (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    (2 * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.pi) * vecMinCoordSq (fun i ↦ z i)
  let Y (n : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := ‖z‖ ^ 2 / ((n + 1 : ℕ) : ℝ)
  have hX_meas (n : ℕ) : Measurable (X n) := measurable_euclidMinCoordSq.const_mul _
  have hY_meas (n : ℕ) : Measurable (Y n) := by dsimp [Y]; fun_prop
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_weibullHalfProbMeasure, ite_eq_left hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ Eq.symm ?_)
    dsimp only
    have _ : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) := nontrivial_euclideanSpace_fin (n + 1)
    rcases hx.lt_or_eq with hx_lt | rfl
    · rw [coe_scaledSphereMinProbMeasure,
        Measure.cdf_map _
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            (2 * ((n + 1 : ℕ) : ℝ) ^ 3 / Real.pi) * sphereMinCoordSq u)
          (by fun_prop)]
      have hpre : ((fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (2 * ((n + 1 : ℕ) : ℝ) ^ 3 / Real.pi) * sphereMinCoordSq u) ⁻¹' Iic x) = ∅ :=
        eq_empty_of_forall_notMem fun u hu ↦
          not_le.mpr (hx_lt.trans_le (mul_nonneg (by positivity) (sphereMinCoordSq_nonneg u))) hu
      rw [hpre, measureReal_empty]
    · rw [scaledSphereMinProbMeasure_eq_map_ratio,
        Measure.cdf_map _ (fun z ↦ X n z / Y n z) ((hX_meas n).div (hY_meas n)).aemeasurable,
        measureReal_eq_zero_iff]
      have hsub : ((fun z ↦ X n z / Y n z) ⁻¹' Iic 0) ⊆ X n ⁻¹' Iic 0 ∪ {z | Y n z = 0} := by
        intro z hz
        by_cases hY0 : Y n z = 0
        · exact Or.inr hY0
        · have hYp : 0 < Y n z := lt_of_le_of_ne (by dsimp [Y]; positivity) (Ne.symm hY0)
          exact Or.inl (by
            simpa [div_mul_cancel₀ _ hYp.ne'] using mul_le_mul_of_nonneg_right hz hYp.le)
      have hX0 : (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) (X n ⁻¹' Iic 0) = 0 := by
        have hc := cdf_scaledGaussianMinProbMeasure_of_nonpos (n + 1) le_rfl
        rwa [coe_scaledGaussianMinProbMeasure, Measure.cdf_map _ (X n) (hX_meas n).aemeasurable,
          measureReal_eq_zero_iff] at hc
      have hY0 : (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) {z | Y n z = 0} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [ae_norm_sq_pos_stdGaussian (n + 1)] with z hz
        exact (div_pos hz (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).ne'
      exact measure_mono_null hsub (measure_union_null hX0 hY0)
  · set Fx : ℝ := cdf (weibullHalfProbMeasure : Measure ℝ) x
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hcont_sub :
          ContinuousAt (fun δ : ℝ ↦ cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 - δ))) 0 :=
        (hF_cont (x * (1 - 0))).comp (f := fun δ : ℝ ↦ x * (1 - δ))
          (by fun_prop : Continuous fun δ : ℝ ↦ x * (1 - δ)).continuousAt
      have hmid : (a + Fx) / 2 < cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 - 0)) := by
        rw [sub_zero, mul_one]; linarith
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
        (hcont_sub.eventually (lt_mem_nhds hmid))
      set δ : ℝ := min (r / 2) (1 / 4)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      have hFδ : (a + Fx) / 2 < cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 - δ)) := hr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith [min_le_left (r / 2) (1 / 4)])
      have hdiff_lim : Tendsto (fun n : ℕ ↦
          cdf (scaledGaussianMinProbMeasure (n + 1) : Measure ℝ) (x * (1 - δ)) -
            (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).real {z | δ ≤ |Y n z - 1|})
          atTop (𝓝 (cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 - δ)) - 0)) :=
        (hX_cdf (x * (1 - δ))).sub (tendsto_measureReal_abs_norm_sq_div_sub_one_ge hδ_pos)
      rw [sub_zero] at hdiff_lim
      filter_upwards [(tendsto_order.mp hdiff_lim).1 a (by linarith [hFδ])] with n hn
      refine hn.trans_le ?_
      rw [scaledSphereMinProbMeasure_eq_map_ratio, coe_scaledGaussianMinProbMeasure,
        Measure.cdf_map _ (X n) (hX_meas n).aemeasurable,
        Measure.cdf_map _ (fun z ↦ X n z / Y n z) ((hX_meas n).div (hY_meas n)).aemeasurable,
        sub_le_iff_le_add]
      refine (measureReal_mono fun z hz ↦ ?_).trans (measureReal_union_le _ _)
      by_cases hbad : δ ≤ |Y n z - 1|
      · exact Or.inr hbad
      · left
        have hY_gt : 1 - δ < Y n z := by linarith [(abs_lt.mp (not_le.mp hbad)).1]
        have hY_pos : 0 < Y n z :=
          (by linarith [min_le_right (r / 2) (1 / 4)] : 0 < 1 - δ).trans hY_gt
        simp only [mem_preimage, mem_Iic] at hz ⊢
        exact (div_le_iff₀ hY_pos).mpr (hz.trans (mul_le_mul_of_nonneg_left hY_gt.le hx.le))
    · have hcont_add :
          ContinuousAt (fun δ : ℝ ↦ cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 + δ))) 0 :=
        (hF_cont (x * (1 + 0))).comp (f := fun δ : ℝ ↦ x * (1 + δ))
          (by fun_prop : Continuous fun δ : ℝ ↦ x * (1 + δ)).continuousAt
      have hmid : cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 + 0)) < (Fx + b) / 2 := by
        rw [add_zero, mul_one]; linarith
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
        (hcont_add.eventually (gt_mem_nhds hmid))
      set δ : ℝ := r / 2
      have hFδ : cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 + δ)) < (Fx + b) / 2 := hr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
      have hsum_lim : Tendsto (fun n : ℕ ↦
          cdf (scaledGaussianMinProbMeasure (n + 1) : Measure ℝ) (x * (1 + δ)) +
            (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).real {z | δ ≤ |Y n z - 1|})
          atTop (𝓝 (cdf (weibullHalfProbMeasure : Measure ℝ) (x * (1 + δ)) + 0)) :=
        (hX_cdf (x * (1 + δ))).add
          (tendsto_measureReal_abs_norm_sq_div_sub_one_ge (half_pos hr_pos))
      rw [add_zero] at hsum_lim
      filter_upwards [(tendsto_order.mp hsum_lim).2 b (by linarith [hFδ])] with n hn
      refine lt_of_le_of_lt ?_ hn
      rw [scaledSphereMinProbMeasure_eq_map_ratio, coe_scaledGaussianMinProbMeasure,
        Measure.cdf_map _ (X n) (hX_meas n).aemeasurable,
        Measure.cdf_map _ (fun z ↦ X n z / Y n z) ((hX_meas n).div (hY_meas n)).aemeasurable]
      have hinc : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin (n + 1))),
          z ∈ (fun z ↦ X n z / Y n z) ⁻¹' Iic x →
            z ∈ X n ⁻¹' Iic (x * (1 + δ)) ∪ {z | δ ≤ |Y n z - 1|} := by
        filter_upwards [ae_norm_sq_pos_stdGaussian (n + 1)] with z hz_pos hz
        have hYz : 0 < Y n z := div_pos hz_pos (by positivity)
        by_cases hbad : δ ≤ |Y n z - 1|
        · exact Or.inr hbad
        · left
          have hY_lt : Y n z < 1 + δ := by linarith [(abs_lt.mp (not_le.mp hbad)).2]
          exact ((div_le_iff₀ hYz).mp hz).trans (mul_le_mul_of_nonneg_left hY_lt.le hx.le)
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)).trans
        (measureReal_union_le _ _)

/-- Subtype-indexed weak convergence of $(2 d^3 / \pi) S_{\min}$ on $S^{d-1}$ to
$\mathrm{Weibull}(1, 1/2)$ along `Filter.comap Subtype.val Filter.atTop`. -/
theorem tendsto_scaledSphereMinProbMeasure_comap :
    Tendsto (fun d : {d : ℕ // 0 < d} ↦ @scaledSphereMinProbMeasure d.1 ⟨d.2.ne'⟩)
      (comap Subtype.val atTop) (𝓝 weibullHalfProbMeasure) := by
  have hg : Tendsto (fun d : {d : ℕ // 0 < d} ↦ d.1 - 1) (comap Subtype.val atTop) atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      ⟨Ici (b + 1), Ici_mem_atTop (b + 1), fun _ hd ↦ Nat.le_sub_one_of_lt hd⟩
  refine (tendsto_scaledSphereMinProbMeasure.comp hg).congr fun ⟨k, hk⟩ ↦ ?_
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ _ => rfl

/-- Pointwise convergence of the CDF of $(2 d^3 / \pi) S_{\min}$ on $S^{d-1}$ to the
$\mathrm{Weibull}(1, 1/2)$ CDF. -/
theorem tendsto_cdf_scaledSphereMinProbMeasure (x : ℝ) :
    Tendsto (fun n : ℕ ↦ cdf (scaledSphereMinProbMeasure (n + 1) : Measure ℝ) x) atTop
      (𝓝 (if x ≤ 0 then 0 else 1 - Real.exp (-Real.sqrt x))) := by
  rw [← cdf_weibullHalfProbMeasure x]
  exact (ProbabilityMeasure.tendsto_iff_tendsto_cdf.mp tendsto_scaledSphereMinProbMeasure) x

end ChiSquaredConcentrationAndSphereLimit

/-! ### 2. Orthogonal and radial invariance on scaled spheres and $O(1 / d^3)$ moment bound -/

section ScaledSphereAndMomentBound

/-- The uniform distribution $\mathrm{Unif}(r \cdot S^{d-1})$ on the sphere of radius $r$ in
$\mathbb{R}^d$. -/
def uniformScaledSphereMeasure (d : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (fun u ↦ r • u.1)

/-- Definitional unfolding of `uniformScaledSphereMeasure`. -/
theorem uniformScaledSphereMeasure_def (d : ℕ) (r : ℝ) :
    uniformScaledSphereMeasure d r =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (fun u ↦ r • u.1) := by rfl

/-- In positive dimension $d$, `uniformScaledSphereMeasure d r` is a probability measure. -/
instance instIsProbabilityMeasureUniformScaledSphereMeasure (d : ℕ) [NeZero d] (r : ℝ) :
    IsProbabilityMeasure (uniformScaledSphereMeasure d r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [uniformScaledSphereMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Minimum squared coordinate $\min_i (T x)_i^2$ of $x \in \mathbb{R}^d$ after applying $T$. -/
def rotMinCoordSq {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vecMinCoordSq (T *ᵥ fun i ↦ x i)

/-- Definitional unfolding of `rotMinCoordSq`. -/
theorem rotMinCoordSq_def {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rotMinCoordSq T x = vecMinCoordSq (T *ᵥ fun i ↦ x i) := by rfl

/-- Continuity of `rotMinCoordSq T`. -/
@[fun_prop] theorem continuous_rotMinCoordSq {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (rotMinCoordSq T) := by
  rw [funext (rotMinCoordSq_def T)]
  refine continuous_vecMinCoordSq.comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  have hc (j : Fin d) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ T i j * x j) :=
    continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))
  fun_prop

/-- Measurability of `rotMinCoordSq T`. -/
@[fun_prop] theorem measurable_rotMinCoordSq {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (rotMinCoordSq T) :=
  (continuous_rotMinCoordSq T).measurable

@[simp, grind =] theorem rotMinCoordSq_smul {d : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rotMinCoordSq T (r • x) = r ^ 2 * rotMinCoordSq T x := by
  have hcoe : (fun i : Fin d ↦ (r • x) i) = r • fun i : Fin d ↦ x i := rfl
  rw [rotMinCoordSq_def, rotMinCoordSq_def, hcoe, Matrix.mulVec_smul, vecMinCoordSq_smul]

@[simp, grind =] theorem rotMinCoordSq_one_coe {d : ℕ} [NeZero d]
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    rotMinCoordSq 1 u.1 = sphereMinCoordSq u := by
  rw [rotMinCoordSq_def, Matrix.one_mulVec, sphereMinCoordSq_def]

/-- The law of $(2 d^3 / (\pi r^2)) \min_i (T x)_i^2$ for
$x \sim \mathrm{Unif}(r \cdot S^{d-1})$. -/
def scaledRotSphereMinProbMeasure (d : ℕ) [NeZero d] (T : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(uniformScaledSphereMeasure d r).map
      (fun x ↦ (2 * (d : ℝ) ^ 3 / (Real.pi * r ^ 2)) * rotMinCoordSq T x),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- Definitional unfolding of `scaledRotSphereMinProbMeasure` on underlying measures. -/
theorem scaledRotSphereMinProbMeasure_def (d : ℕ) [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    (scaledRotSphereMinProbMeasure d T r : Measure ℝ) =
      (uniformScaledSphereMeasure d r).map
        (fun x ↦ (2 * (d : ℝ) ^ 3 / (Real.pi * r ^ 2)) * rotMinCoordSq T x) := by rfl

@[simp] theorem coe_scaledRotSphereMinProbMeasure (d : ℕ) [NeZero d]
    (T : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    (scaledRotSphereMinProbMeasure d T r : Measure ℝ) =
      (uniformScaledSphereMeasure d r).map
        (fun x ↦ (2 * (d : ℝ) ^ 3 / (Real.pi * r ^ 2)) * rotMinCoordSq T x) := by rfl

private def orthogonalMatrixLinearIsometryEquiv {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (T *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  invFun x := WithLp.toLp 2 (Tᵀ *ᵥ x.ofLp)
  left_inv x := by
    ext i
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT,
      Matrix.one_mulVec]
  right_inv x := by
    ext i
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hT,
      Matrix.one_mulVec]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h1 : (∑ i : Fin d, ((WithLp.toLp 2 (T *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin d)) i) ^ 2) =
        (T *ᵥ x.ofLp) ⬝ᵥ (T *ᵥ x.ofLp) := by simp [dotProduct, sq]
    have h2 : (∑ i : Fin d, (x i) ^ 2) = x.ofLp ⬝ᵥ x.ofLp := by simp [dotProduct, sq]
    change (∑ i : Fin d, ((WithLp.toLp 2 (T *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin d)) i) ^ 2) =
      ∑ i : Fin d, (x i) ^ 2
    rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hT, Matrix.vecMul_one]

/-- Orthogonal invariance of `rotMinCoordSq` on the unit sphere for $T \in O(d)$. -/
theorem map_rotMinCoordSq_uniformSphereMeasure {d : ℕ} [NeZero d]
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (fun u ↦ rotMinCoordSq T u.1) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map sphereMinCoordSq := by
  let f := orthogonalMatrixLinearIsometryEquiv hT
  let g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hcomp : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ rotMinCoordSq T u.1) =
      sphereMinCoordSq ∘ g := funext fun _ ↦ rfl
  rw [hcomp, ← Measure.map_map measurable_sphereMinCoordSq (f.continuous.measurable.subtype_map _),
    f.map_uniformSphereMeasure]

/-- Exact finite-$d$ orthogonal and radial invariance: for $T \in O(d)$ and $r > 0$, pushing
`uniformScaledSphereMeasure d r` forward along
$(2 d^3 / (\pi r^2)) \mathrm{rotMinCoordSq}(T, \cdot)$ equals
`(scaledSphereMinProbMeasure d : Measure ℝ)`. -/
theorem map_rotMinCoordSq_uniformScaledSphereMeasure {d : ℕ} [NeZero d]
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {r : ℝ} (hr : 0 < r) :
    (uniformScaledSphereMeasure d r).map
        (fun x ↦ (2 * (d : ℝ) ^ 3 / (Real.pi * r ^ 2)) * rotMinCoordSq T x) =
      (scaledSphereMinProbMeasure d : Measure ℝ) := by
  rw [uniformScaledSphereMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hr_ne : r ≠ 0 := hr.ne'
  have hcomp : ((fun x ↦ (2 * (d : ℝ) ^ 3 / (Real.pi * r ^ 2)) * rotMinCoordSq T x) ∘
        fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ r • u.1) =
      (fun y : ℝ ↦ (2 * (d : ℝ) ^ 3 / Real.pi) * y) ∘ fun u ↦ rotMinCoordSq T u.1 := by
    funext u; simp only [Function.comp_apply, rotMinCoordSq_smul]; field_simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_rotMinCoordSq_uniformSphereMeasure hT,
    Measure.map_map (by fun_prop) measurable_sphereMinCoordSq, coe_scaledSphereMinProbMeasure]
  rfl

/-- `ProbabilityMeasure` form of exact finite-$d$ orthogonal and radial invariance. -/
theorem scaledRotSphereMinProbMeasure_eq {d : ℕ} [NeZero d]
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {r : ℝ} (hr : 0 < r) :
    scaledRotSphereMinProbMeasure d T r = scaledSphereMinProbMeasure d :=
  ProbabilityMeasure.toMeasure_injective (map_rotMinCoordSq_uniformScaledSphereMeasure hT hr)

/-- Exact expectation scaling on $\mathrm{Unif}(r \cdot S^{d-1})$ for $T \in O(d)$ and
$r \in \mathbb{R}$. -/
theorem integral_rotMinCoordSq_uniformScaledSphereMeasure {d : ℕ} [NeZero d]
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin d) ℝ) (r : ℝ) :
    (∫ x, rotMinCoordSq T x ∂uniformScaledSphereMeasure d r) =
      r ^ 2 * ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [uniformScaledSphereMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [rotMinCoordSq_smul, integral_const_mul]
  congr 1
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ y, y ∂μ) (map_rotMinCoordSq_uniformSphereMeasure hT)
  have h1 : (∫ y, y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ rotMinCoordSq T u.1)) =
      ∫ u, rotMinCoordSq T u.1 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    integral_map (by fun_prop) aestronglyMeasurable_id
  have h2 : (∫ y, y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map sphereMinCoordSq) =
      ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    integral_map measurable_sphereMinCoordSq.aemeasurable aestronglyMeasurable_id
  exact h1.symm.trans (h.trans h2)

/-- For any family $T_d \in O(d)$ and radii $r_d > 0$, $(2 d^3 / (\pi r_d^2)) S_{\min}(T_d, r_d)$
under $\mathrm{Unif}(r_d \cdot S^{d-1})$ converges weakly to $\mathrm{Weibull}(1, 1/2)$. -/
theorem tendsto_scaledRotSphereMinProbMeasure
    (T : ∀ d : ℕ, Matrix.orthogonalGroup (Fin d) ℝ)
    {r : ℕ → ℝ} (hr : ∀ d : ℕ, 0 < r d) :
    Tendsto (fun n : ℕ ↦
      scaledRotSphereMinProbMeasure (n + 1)
        (T (n + 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r (n + 1)))
      atTop (𝓝 weibullHalfProbMeasure) := by
  simp_rw [scaledRotSphereMinProbMeasure_eq (T _).2 (hr _)]
  exact tendsto_scaledSphereMinProbMeasure

/-- Subtype-indexed form of weak convergence of $(2 d^3 / (\pi r_d^2)) S_{\min}(T_d, r_d)$ to
$\mathrm{Weibull}(1, 1/2)$ along `Filter.comap Subtype.val Filter.atTop`. -/
theorem tendsto_scaledRotSphereMinProbMeasure_comap
    (T : ∀ d : ℕ, Matrix.orthogonalGroup (Fin d) ℝ)
    {r : ℕ → ℝ} (hr : ∀ d : ℕ, 0 < r d) :
    Tendsto (fun d : {d : ℕ // 0 < d} ↦
      @scaledRotSphereMinProbMeasure d.1 ⟨d.2.ne'⟩
        (T d.1 : Matrix (Fin d.1) (Fin d.1) ℝ) (r d.1))
      (comap Subtype.val atTop) (𝓝 weibullHalfProbMeasure) := by
  refine tendsto_scaledSphereMinProbMeasure_comap.congr fun d ↦ ?_
  let _ : NeZero d.1 := ⟨d.2.ne'⟩
  exact (scaledRotSphereMinProbMeasure_eq (T d.1).2 (hr d.1)).symm

private lemma integral_vecMinCoordSq_stdGaussian_eq_mul_sphere (d : ℕ) [NeZero d] :
    (∫ z : EuclideanSpace ℝ (Fin d), vecMinCoordSq (fun i ↦ z i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) * ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have _ : IsProbabilityMeasure (chiMeasure d 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hdecomp (z : EuclideanSpace ℝ (Fin d)) :
      vecMinCoordSq (fun i ↦ z i) = ‖z‖ ^ 2 * sphereMinCoordSq (sphereDirection e z) := by
    conv_lhs => rw [← norm_smul_sphereDirection e z]
    have hcoe : (fun i : Fin d ↦ (‖z‖ • (sphereDirection e z : EuclideanSpace ℝ (Fin d))) i) =
        ‖z‖ • fun i : Fin d ↦ (sphereDirection e z).1 i := rfl
    rw [hcoe, vecMinCoordSq_smul, sphereMinCoordSq_def]
  set Φ : EuclideanSpace ℝ (Fin d) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ :=
    fun z ↦ (sphereDirection e z, ‖z‖)
  have hΦ : Measurable Φ := (measurable_sphereDirection e).prodMk measurable_norm
  have hprod_eq : (stdGaussian (EuclideanSpace ℝ (Fin d))).map Φ =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod (chiMeasure d 1) := by
    simpa [Φ, finrank_euclideanSpace, Fintype.card_fin] using
      stdGaussian_map_sphereDirection_prod_norm (E := EuclideanSpace ℝ (Fin d)) e
  have hchi_sq : ∫ r : ℝ, r ^ 2 ∂chiMeasure d 1 = (d : ℝ) := by
    have h := congrArg (fun μ : Measure ℝ ↦ ∫ r, r ^ 2 ∂μ)
      (stdGaussian_map_norm (EuclideanSpace ℝ (Fin d)))
    rw [integral_map (by fun_prop) (by fun_prop), finrank_euclideanSpace, Fintype.card_fin] at h
    rw [← h]
    have h2 := congrArg (fun μ : Measure ℝ ↦ ∫ y, y ∂μ)
      (stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d)))
    rwa [integral_map (by fun_prop) (by fun_prop), finrank_euclideanSpace, Fintype.card_fin,
      integral_id_chiSquaredMeasure (Nat.cast_nonneg d)] at h2
  rw [integral_congr_ae (ae_of_all _ hdecomp)]
  have hmap : (∫ z, ‖z‖ ^ 2 * sphereMinCoordSq (sphereDirection e z)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ,
        sphereMinCoordSq p.1 * p.2 ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map Φ := by
    rw [integral_map hΦ.aemeasurable]
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    · rw [hprod_eq]
      exact (measurable_sphereMinCoordSq.comp measurable_fst |>.mul
        (measurable_snd.pow_const 2)).aestronglyMeasurable
  rw [hmap, hprod_eq, integral_prod_mul sphereMinCoordSq (fun r : ℝ ↦ r ^ 2), hchi_sq, mul_comm]

/-- Uniform $O(1 / d^3)$ expectation bound: there exists $C > 0$ such that for all $d \ge 1$,
$\mathbb{E}_{U \sim \mathrm{Unif}(S^{d-1})}[\min_i U_i^2] \le C / d^3$. -/
theorem exists_integral_sphereMinCoordSq_le :
    ∃ C > 0, ∀ (d : ℕ) [NeZero d],
      (∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
        C / (d : ℝ) ^ 3 := by
  let c₀ : ℝ := (2 / √(2 * Real.pi)) * Real.exp (-1 / 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨(2 + 2 * Real.exp c₀) / c₀ ^ 2, by positivity, fun d _ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let μ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hvec_eq : (∫ z : EuclideanSpace ℝ (Fin d), vecMinCoordSq (fun i ↦ z i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = ∫ v : Fin d → ℝ, vecMinCoordSq v ∂μ_pi := by
    rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
      continuous_euclidMinCoordSq.aestronglyMeasurable]
  have hv_int : Integrable (vecMinCoordSq (d := d)) μ_pi := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    refine (((measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) 0).integrable_comp
      hsq.aestronglyMeasurable).mpr hsq).mono' continuous_vecMinCoordSq.aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (vecMinCoordSq_nonneg v)]; exact vecMinCoordSq_le v 0
  let S : ℝ → ℝ := fun t ↦ (gaussianReal 0 1).real {y : ℝ | t < y ^ 2}
  have hlayer := hv_int.integral_eq_integral_meas_lt (ae_of_all _ vecMinCoordSq_nonneg)
  have hpi_tail (t : ℝ) : μ_pi.real {v : Fin d → ℝ | t < vecMinCoordSq v} = S t ^ d := by
    have hset : {v : Fin d → ℝ | t < vecMinCoordSq v} =
        Set.univ.pi fun _ : Fin d ↦ {y : ℝ | t < y ^ 2} := by ext v; simp
    rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; simp [S, measureReal_def]
  have hS_int_val : ∫ t in Ioi (0 : ℝ), S t = 1 := by
    have hsq_g : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hl1 := hsq_g.integral_eq_integral_meas_lt (ae_of_all _ sq_nonneg)
    exact hl1.symm.trans (by simpa using integral_sq_gaussianReal 0 1)
  have hS_intble : IntegrableOn S (Ioi 0) volume := by
    by_contra hnot; exact one_ne_zero (hS_int_val.symm.trans (integral_undef hnot))
  have hgam_intble : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ))) (Ioi 0) volume := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) (by norm_num)
      (mul_pos hd_pos hc₀_pos)
  have hgam_val : (∫ t in Ioi (0 : ℝ), Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ))) =
      2 / (c₀ ^ 2 * (d : ℝ) ^ 2) := by
    have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (q := 0) (b := (d : ℝ) * c₀)
      (by norm_num) (by norm_num) (mul_pos hd_pos hc₀_pos)
    rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ))) =
        ∫ t in Ioi (0 : ℝ), t ^ (0 : ℝ) * Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ)) by simp,
      hg, show -(0 + 1) / (1 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      show 1 / (1 / 2 : ℝ) = 2 by norm_num, show (0 + 1) / (1 / 2 : ℝ) = 2 by norm_num,
      Real.Gamma_two, mul_one, Real.rpow_neg (mul_pos hd_pos hc₀_pos).le, Real.rpow_natCast]
    field_simp
  have hSt_le_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : S t ≤ Real.exp (-(c₀ * √t)) := by
    have hm : MeasurableSet {y : ℝ | y ^ 2 ≤ t} :=
      measurableSet_le (measurable_id.pow_const 2) measurable_const
    have hcompl : {y : ℝ | t < y ^ 2} = {y : ℝ | y ^ 2 ≤ t}ᶜ := by ext y; simp
    have hb := (gaussianReal_sq_le_bounds ht0).1
    have hp_ge : c₀ * √t ≤ (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t} := by
      calc c₀ * √t = (2 / √(2 * Real.pi)) * √t * Real.exp (-1 / 2) := by dsimp [c₀]; ring
        _ ≤ (2 / √(2 * Real.pi)) * √t * Real.exp (-t / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t} := hb
    have hSt_eq : S t = 1 - (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≤ t} := by
      dsimp [S]; rw [hcompl, probReal_compl_eq_one_sub hm]
    calc S t ≤ 1 - c₀ * √t := by linarith
      _ ≤ Real.exp (-(c₀ * √t)) := by linarith [Real.add_one_le_exp (-(c₀ * √t))]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      S t ^ d ≤ Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ)) +
        (Real.exp c₀ * (Real.exp ((d : ℝ) * c₀))⁻¹) * S t := by
    intro t ht
    have hS_nn : 0 ≤ S t := measureReal_nonneg
    rcases le_or_gt t 1 with ht1 | ht1
    · refine (pow_le_pow_left₀ hS_nn (hSt_le_of_le_one (le_of_lt ht) ht1) d).trans ?_
      rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow,
        show (d : ℝ) * -(c₀ * t ^ (1 / 2 : ℝ)) = -((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ) by ring]
      exact le_add_of_nonneg_right (by positivity)
    · have hS_le1 : S t ≤ Real.exp (-c₀) := by
        have hm : S t ≤ S 1 := by dsimp [S]; exact measureReal_mono fun y hy ↦ ht1.trans hy
        exact hm.trans (by simpa using hSt_le_of_le_one zero_le_one le_rfl)
      refine le_add_of_nonneg_of_le (Real.exp_nonneg _) ?_
      conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos d), pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ hS_nn
      calc S t ^ (d - 1) ≤ (Real.exp (-c₀)) ^ (d - 1) := pow_le_pow_left₀ hS_nn hS_le1 (d - 1)
        _ = Real.exp (((d - 1 : ℕ) : ℝ) * (-c₀)) := (Real.exp_nat_mul _ (d - 1)).symm
        _ = Real.exp c₀ * (Real.exp ((d : ℝ) * c₀))⁻¹ := by
            rw [Nat.cast_sub (NeZero.pos d), Nat.cast_one,
              show ((d : ℝ) - 1) * (-c₀) = c₀ + -((d : ℝ) * c₀) by ring,
              Real.exp_add, Real.exp_neg]
  have hRHS_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ)) +
        (Real.exp c₀ * (Real.exp ((d : ℝ) * c₀))⁻¹) * S t) (Ioi 0) volume :=
    hgam_intble.add (hS_intble.const_mul _)
  have hSd_anti : Antitone (fun t : ℝ ↦ S t ^ d) := fun a b hab ↦
    pow_le_pow_left₀ measureReal_nonneg
      (by dsimp [S]; exact measureReal_mono fun y (hy : b < y ^ 2) ↦ hab.trans_lt hy) d
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ S t ^ d) (Ioi 0) volume :=
    hRHS_int.mono' hSd_anti.measurable.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg measureReal_nonneg d)]; exact hpt t ht)
  have hexp_inv_le : (Real.exp ((d : ℝ) * c₀))⁻¹ ≤ 2 / (c₀ ^ 2 * (d : ℝ) ^ 2) := by
    set u : ℝ := (d : ℝ) * c₀
    have hu_pos : 0 < u := mul_pos hd_pos hc₀_pos
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    have h3 : u ^ 2 / 2 ≤ ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) := by
      have hexp : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hexp]; linarith
    rw [inv_le_comm₀ (Real.exp_pos u) (by positivity), inv_div]
    exact (show c₀ ^ 2 * (d : ℝ) ^ 2 / 2 = u ^ 2 / 2 by dsimp [u]; ring).trans_le (h3.trans hsum)
  have hW_bound : ∫ v : Fin d → ℝ, vecMinCoordSq v ∂μ_pi ≤
      ((2 + 2 * Real.exp c₀) / c₀ ^ 2) / (d : ℝ) ^ 2 := by
    rw [hlayer]; simp_rw [hpi_tail]
    calc ∫ t in Ioi (0 : ℝ), S t ^ d
        ≤ ∫ t in Ioi (0 : ℝ), (Real.exp (-((d : ℝ) * c₀) * t ^ (1 / 2 : ℝ)) +
            (Real.exp c₀ * (Real.exp ((d : ℝ) * c₀))⁻¹) * S t) :=
          setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioi hpt
      _ = 2 / (c₀ ^ 2 * (d : ℝ) ^ 2) + Real.exp c₀ * (Real.exp ((d : ℝ) * c₀))⁻¹ := by
          rw [integral_add hgam_intble (hS_intble.const_mul _), integral_const_mul,
            hgam_val, hS_int_val, mul_one]
      _ ≤ 2 / (c₀ ^ 2 * (d : ℝ) ^ 2) + Real.exp c₀ * (2 / (c₀ ^ 2 * (d : ℝ) ^ 2)) := by gcongr
      _ = ((2 + 2 * Real.exp c₀) / c₀ ^ 2) / (d : ℝ) ^ 2 := by ring
  have hrel := integral_vecMinCoordSq_stdGaussian_eq_mul_sphere d
  rw [hvec_eq] at hrel
  rw [le_div_iff₀' (pow_pos hd_pos 3)]
  calc (d : ℝ) ^ 3 * ∫ u, sphereMinCoordSq u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      = (d : ℝ) ^ 2 * ∫ v : Fin d → ℝ, vecMinCoordSq v ∂μ_pi := by
        rw [hrel]; ring
    _ ≤ (d : ℝ) ^ 2 * (((2 + 2 * Real.exp c₀) / c₀ ^ 2) / (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hW_bound (sq_nonneg _)
    _ = (2 + 2 * Real.exp c₀) / c₀ ^ 2 := mul_div_cancel₀ _ (pow_pos hd_pos 2).ne'

end ScaledSphereAndMomentBound

/-! ### 3. Expectations of quadratic matrix products for uncorrelated and Gaussian matrices -/

section RandomMatrixExpectation

private local instance instContinuousENormMatrix {m k : ℕ} :
    ContinuousENorm (Matrix (Fin m) (Fin k) ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix (Fin m) (Fin k) ℝ)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix (Fin m) (Fin k) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

private lemma matrix_eq_sum_single {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin k, (M i j) • Matrix.single i j (1 : ℝ) := by
  ext r c
  rw [Matrix.sum_apply, Finset.sum_eq_single r
    (fun i _ hi ↦ by
      rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun hr ↦ absurd (Finset.mem_univ r) hr),
    Matrix.sum_apply, Finset.sum_eq_single c
      (fun j _ hj ↦ by simp [hj]) (fun hc ↦ absurd (Finset.mem_univ c) hc)]
  simp

private lemma integral_matrix_eq_of_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m k : ℕ} {M : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    (∫ ω, M ω ∂μ) = Matrix.of (fun i j ↦ ∫ ω, M ω i j ∂μ) := by
  have hrow (i : Fin m) :
      (∫ ω, (∑ j : Fin k, (M ω i j) • Matrix.single i j (1 : ℝ)) ∂μ) =
        ∑ j : Fin k, (∫ ω, M ω i j ∂μ) • Matrix.single i j (1 : ℝ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hM i j).smul_const (Matrix.single i j 1)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const (fun ω ↦ M ω i j) _
  calc (∫ ω, M ω ∂μ)
      = ∫ ω, (∑ i : Fin m, ∑ j : Fin k, (M ω i j) • Matrix.single i j (1 : ℝ)) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ matrix_eq_sum_single (M ω))
    _ = ∑ i : Fin m, ∫ ω, (∑ j : Fin k, (M ω i j) • Matrix.single i j (1 : ℝ)) ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hM i j).smul_const (Matrix.single i j 1)
    _ = ∑ i : Fin m, ∑ j : Fin k, (∫ ω, M ω i j ∂μ) • Matrix.single i j (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = Matrix.of (fun i j ↦ ∫ ω, M ω i j ∂μ) :=
        (matrix_eq_sum_single (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ)).symm

private lemma integrable_pair_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {ε : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (i i' : Fin d) (j j' : Fin n) :
    Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ := by
  by_cases h : (i, j) = (i', j')
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simpa [sq] using hsq_int i j
  · exact hmix_int i j i' j' h

/-- Entrywise expectation $\mathbb{E}[(\varepsilon A \varepsilon)_{ij}] = \sigma^2 A_{ji}$ for a
random matrix $\varepsilon$ with entrywise second moment $\sigma^2$ and vanishing off-diagonal
product expectations. -/
theorem integral_mul_matrix_mul_apply_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin d) (j : Fin n) :
    (∫ ω, (ε ω * A * ε ω) i j ∂μ) = σ ^ 2 * A j i := by
  have hpair (l : Fin n) (k : Fin d) : Integrable (fun ω ↦ A l k * (ε ω i l * ε ω k j)) μ :=
    (integrable_pair_of_uncorrelated hsq_int hmix_int i k l j).const_mul (A l k)
  have hexp (ω : Ω) :
      (ε ω * A * ε ω) i j = ∑ l : Fin n, ∑ k : Fin d, A l k * (ε ω i l * ε ω k j) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hpair l k]
  have hterm (l : Fin n) (k : Fin d) :
      ∫ ω, A l k * (ε ω i l * ε ω k j) ∂μ =
        if l = j then (if k = i then A j i * σ ^ 2 else 0) else 0 := by
    rw [integral_const_mul]
    by_cases hlj : l = j
    · subst hlj
      by_cases hki : k = i
      · subst hki; simp [← sq, hsq k l]
      · have hne : (i, l) ≠ (k, l) := fun hp ↦ hki (Prod.mk.inj hp).1.symm
        simp [hki, hmix i l k l hne]
    · have hne : (i, l) ≠ (k, j) := fun hp ↦ hlj (Prod.mk.inj hp).2
      simp [hlj, hmix i l k j hne]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hpair _ k, hterm]
  simp [mul_comm]

/-- Bochner matrix expectation $\mathbb{E}[\varepsilon A \varepsilon] = \sigma^2 A^\top$ for a
random matrix $\varepsilon$ with entrywise second moment $\sigma^2$ and vanishing off-diagonal
product expectations. -/
theorem integral_mul_matrix_mul_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    (∫ ω, ε ω * A * ε ω ∂μ) = (σ ^ 2) • Aᵀ := by
  have hentry_int (i : Fin d) (j : Fin n) : Integrable (fun ω ↦ (ε ω * A * ε ω) i j) μ := by
    have hexp : (fun ω ↦ (ε ω * A * ε ω) i j) =
        fun ω ↦ ∑ l : Fin n, ∑ k : Fin d, A l k * (ε ω i l * ε ω k j) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_pair_of_uncorrelated hsq_int hmix_int i k l j).const_mul (A l k)
  rw [integral_matrix_eq_of_apply hentry_int]
  ext i j
  rw [Matrix.of_apply,
    integral_mul_matrix_mul_apply_of_uncorrelated hsq_int hsq hmix_int hmix A i j,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]

/-- Entrywise expectation
$\mathbb{E}[(\varepsilon B \varepsilon^\top)_{ij}] = \sigma^2 \mathrm{tr}(B) \delta_{ij}$ for a
random matrix $\varepsilon$ with entrywise second moment $\sigma^2$ and vanishing off-diagonal
product expectations. -/
theorem integral_mul_matrix_mul_transpose_apply_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin d) :
    (∫ ω, (ε ω * B * (ε ω)ᵀ) i j ∂μ) =
      σ ^ 2 * B.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hpair (l k : Fin n) : Integrable (fun ω ↦ B l k * (ε ω i l * ε ω j k)) μ :=
    (integrable_pair_of_uncorrelated hsq_int hmix_int i j l k).const_mul (B l k)
  have hexp (ω : Ω) :
      (ε ω * B * (ε ω)ᵀ) i j = ∑ l : Fin n, ∑ k : Fin n, B l k * (ε ω i l * ε ω j k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hpair l k]
  have hterm (l k : Fin n) :
      ∫ ω, B l k * (ε ω i l * ε ω j k) ∂μ =
        if i = j then (if l = k then B l l * σ ^ 2 else 0) else 0 := by
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hlk : l = k
      · subst hlk; simp [← sq, hsq i l]
      · have hne : (i, l) ≠ (i, k) := fun hp ↦ hlk (Prod.mk.inj hp).2
        simp [hlk, hmix i l i k hne]
    · have hne : (i, l) ≠ (j, k) := fun hp ↦ hij (Prod.mk.inj hp).1
      simp [hij, hmix i l j k hne]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hpair _ k, hterm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, Matrix.trace, Matrix.diag_apply,
      Matrix.one_apply_eq, ← Finset.sum_mul]
    ring
  · simp [hij, Matrix.one_apply_ne hij]

/-- Bochner matrix expectation $\mathbb{E}[\varepsilon B \varepsilon^\top] =
\sigma^2 \mathrm{tr}(B) I_d$ for a random matrix $\varepsilon$ with entrywise second moment
$\sigma^2$ and vanishing off-diagonal product expectations. -/
theorem integral_mul_matrix_mul_transpose_of_uncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hsq_int : ∀ i j, Integrable (fun ω ↦ (ε ω i j) ^ 2) μ)
    (hsq : ∀ i j, ∫ ω, (ε ω i j) ^ 2 ∂μ = σ ^ 2)
    (hmix_int : ∀ i j i' j', (i, j) ≠ (i', j') → Integrable (fun ω ↦ ε ω i j * ε ω i' j') μ)
    (hmix : ∀ i j i' j', (i, j) ≠ (i', j') → ∫ ω, ε ω i j * ε ω i' j' ∂μ = 0)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, ε ω * B * (ε ω)ᵀ ∂μ) = (σ ^ 2 * B.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hentry_int (i j : Fin d) : Integrable (fun ω ↦ (ε ω * B * (ε ω)ᵀ) i j) μ := by
    have hexp : (fun ω ↦ (ε ω * B * (ε ω)ᵀ) i j) =
        fun ω ↦ ∑ l : Fin n, ∑ k : Fin n, B l k * (ε ω i l * ε ω j k) := funext fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_pair_of_uncorrelated hsq_int hmix_int i j l k).const_mul (B l k)
  rw [integral_matrix_eq_of_apply hentry_int]
  ext i j
  rw [Matrix.of_apply,
    integral_mul_matrix_mul_transpose_apply_of_uncorrelated hsq_int hsq hmix_int hmix B i j,
    Matrix.smul_apply, smul_eq_mul]

/-- Mean-zero covariance specialization of $\mathbb{E}[\varepsilon A \varepsilon] = \sigma^2 A^\top$
for square-integrable uncorrelated random matrices on a probability space. -/
theorem integral_mul_matrix_mul_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hmem : ∀ i j, MemLp (fun ω ↦ ε ω i j) 2 μ)
    (hmean : ∀ i j, ∫ ω, ε ω i j ∂μ = 0)
    (hvar : ∀ i j, Var[fun ω ↦ ε ω i j; μ] = σ ^ 2)
    (hcov : ∀ i j i' j', (i, j) ≠ (i', j') →
      cov[fun ω ↦ ε ω i j, fun ω ↦ ε ω i' j'; μ] = 0)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    (∫ ω, ε ω * A * ε ω ∂μ) = (σ ^ 2) • Aᵀ := by
  refine integral_mul_matrix_mul_of_uncorrelated
    (fun i j ↦ (hmem i j).integrable_sq)
    (fun i j ↦ by
      have hv := hvar i j; rw [variance_eq_sub (hmem i j)] at hv
      simpa [Pi.pow_apply, hmean i j] using hv)
    (fun i j i' j' _ ↦ (hmem i j).integrable_mul (hmem i' j'))
    (fun i j i' j' hne ↦ by
      have hc := hcov i j i' j' hne
      rw [covariance_eq_sub (hmem i j) (hmem i' j'), hmean i j, hmean i' j'] at hc
      simpa [Pi.mul_apply] using hc) A

/-- Mean-zero covariance specialization of
$\mathbb{E}[\varepsilon B \varepsilon^\top] = \sigma^2 \mathrm{tr}(B) I_d$ for square-integrable
uncorrelated random matrices on a probability space. -/
theorem integral_mul_matrix_mul_transpose_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ}
    {ε : Ω → Matrix (Fin d) (Fin n) ℝ} {σ : ℝ}
    (hmem : ∀ i j, MemLp (fun ω ↦ ε ω i j) 2 μ)
    (hmean : ∀ i j, ∫ ω, ε ω i j ∂μ = 0)
    (hvar : ∀ i j, Var[fun ω ↦ ε ω i j; μ] = σ ^ 2)
    (hcov : ∀ i j i' j', (i, j) ≠ (i', j') →
      cov[fun ω ↦ ε ω i j, fun ω ↦ ε ω i' j'; μ] = 0)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (∫ ω, ε ω * B * (ε ω)ᵀ ∂μ) = (σ ^ 2 * B.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine integral_mul_matrix_mul_transpose_of_uncorrelated
    (fun i j ↦ (hmem i j).integrable_sq)
    (fun i j ↦ by
      have hv := hvar i j; rw [variance_eq_sub (hmem i j)] at hv
      simpa [Pi.pow_apply, hmean i j] using hv)
    (fun i j i' j' _ ↦ (hmem i j).integrable_mul (hmem i' j'))
    (fun i j i' j' hne ↦ by
      have hc := hcov i j i' j' hne
      rw [covariance_eq_sub (hmem i j) (hmem i' j'), hmean i j, hmean i' j'] at hc
      simpa [Pi.mul_apply] using hc) B

private lemma memLp_apply_scaledGaussianMatrix_two (d n : ℕ) (σ : ℝ) (i : Fin d) (j : Fin n) :
    MemLp (fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j) 2 (scaledGaussianMatrix d n σ) := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure]
  exact memLp_apply_matrixNormalMeasure 0 ((σ ^ 2) • 1) 1 i j 2

private lemma integral_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ) (i : Fin d) (j : Fin n) :
    (∫ E, E i j ∂scaledGaussianMatrix d n σ) = 0 := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure, integral_apply_matrixNormalMeasure]; rfl

private lemma covariance_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ)
    (i i' : Fin d) (j j' : Fin n) :
    cov[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j,
        fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i' j';
        scaledGaussianMatrix d n σ] =
      σ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i i' * (1 : Matrix (Fin n) (Fin n) ℝ) j j' := by
  rw [scaledGaussianMatrix_eq_matrixNormalMeasure,
    covariance_matrixNormalMeasure 0 (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      Matrix.PosSemidef.one i i' j j']
  simp

private lemma var_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ) (i : Fin d) (j : Fin n) :
    Var[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j; scaledGaussianMatrix d n σ] = σ ^ 2 := by
  rw [← covariance_self (memLp_apply_scaledGaussianMatrix_two d n σ i j).aemeasurable,
    covariance_apply_scaledGaussianMatrix]
  simp

private lemma cov_ne_apply_scaledGaussianMatrix (d n : ℕ) (σ : ℝ)
    {i i' : Fin d} {j j' : Fin n} (hne : (i, j) ≠ (i', j')) :
    cov[fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i j,
        fun E : Matrix (Fin d) (Fin n) ℝ ↦ E i' j';
        scaledGaussianMatrix d n σ] = 0 := by
  rw [covariance_apply_scaledGaussianMatrix]
  by_cases hi : i = i'
  · subst hi; simp [Matrix.one_apply_ne (fun hj : j = j' ↦ hne (Prod.ext rfl hj))]
  · simp [Matrix.one_apply_ne hi]

/-- For $E \sim \mathrm{scaledGaussianMatrix}\, d\, n\, \sigma$ and
$A \in M_{n \times d}(\mathbb{R})$, $\mathbb{E}[E A E] = \sigma^2 A^\top$. -/
theorem integral_mul_scaledGaussianMatrix {d n : ℕ} (σ : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    (∫ E, E * A * E ∂scaledGaussianMatrix d n σ) = (σ ^ 2) • Aᵀ :=
  integral_mul_matrix_mul_of_cov_eq_zero
    (memLp_apply_scaledGaussianMatrix_two d n σ)
    (integral_apply_scaledGaussianMatrix d n σ)
    (var_apply_scaledGaussianMatrix d n σ)
    (fun _ _ _ _ hne ↦ cov_ne_apply_scaledGaussianMatrix d n σ hne) A

/-- Entrywise form of `integral_mul_scaledGaussianMatrix`. -/
theorem integral_mul_scaledGaussianMatrix_apply {d n : ℕ} (σ : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin d) (j : Fin n) :
    (∫ E, (E * A * E) i j ∂scaledGaussianMatrix d n σ) = σ ^ 2 * A j i := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin n) ℝ ↦ M i j)
    (integral_mul_scaledGaussianMatrix σ A)
  have hmem := memLp_apply_scaledGaussianMatrix_two d n σ
  have hentry (r : Fin d) (c : Fin n) :
      Integrable (fun E ↦ (E * A * E) r c) (scaledGaussianMatrix d n σ) := by
    have hexp : (fun E : Matrix (Fin d) (Fin n) ℝ ↦ (E * A * E) r c) =
        fun E ↦ ∑ l : Fin n, ∑ k : Fin d, A l k * (E r l * E k c) := funext fun E ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      ((hmem r l).integrable_mul (hmem k c)).const_mul (A l k)
  rw [integral_matrix_eq_of_apply hentry] at h
  simpa using h

/-- For $E \sim \mathrm{scaledGaussianMatrix}\, d\, n\, \sigma$ and
$B \in M_{n \times n}(\mathbb{R})$, $\mathbb{E}[E B E^\top] = \sigma^2 \mathrm{tr}(B) I_d$. -/
theorem integral_mul_transpose_scaledGaussianMatrix {d n : ℕ} (σ : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (∫ E, E * B * Eᵀ ∂scaledGaussianMatrix d n σ) =
      (σ ^ 2 * B.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  integral_mul_matrix_mul_transpose_of_cov_eq_zero
    (memLp_apply_scaledGaussianMatrix_two d n σ)
    (integral_apply_scaledGaussianMatrix d n σ)
    (var_apply_scaledGaussianMatrix d n σ)
    (fun _ _ _ _ hne ↦ cov_ne_apply_scaledGaussianMatrix d n σ hne) B

/-- Entrywise form of `integral_mul_transpose_scaledGaussianMatrix`. -/
theorem integral_mul_transpose_scaledGaussianMatrix_apply {d n : ℕ} (σ : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin d) :
    (∫ E, (E * B * Eᵀ) i j ∂scaledGaussianMatrix d n σ) =
      σ ^ 2 * B.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j)
    (integral_mul_transpose_scaledGaussianMatrix σ B)
  have hmem := memLp_apply_scaledGaussianMatrix_two d n σ
  have hentry (r c : Fin d) :
      Integrable (fun E ↦ (E * B * Eᵀ) r c) (scaledGaussianMatrix d n σ) := by
    have hexp : (fun E : Matrix (Fin d) (Fin n) ℝ ↦ (E * B * Eᵀ) r c) =
        fun E ↦ ∑ l : Fin n, ∑ k : Fin n, B l k * (E r l * E c k) := funext fun E ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun l _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      ((hmem r l).integrable_mul (hmem c k)).const_mul (B l k)
  rw [integral_matrix_eq_of_apply hentry] at h
  simpa using h

end RandomMatrixExpectation

end Papers.arxiv_2103_05660

end

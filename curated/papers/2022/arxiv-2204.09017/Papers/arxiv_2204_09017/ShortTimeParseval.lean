module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, "Short time
   quaternion quadratic phase Fourier transform and its uncertainty principles",
   arXiv:2204.09017 (v1), https://arxiv.org/abs/2204.09017. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09017.ShortTime

/-!
# Short-Time Quaternion Quadratic Phase Fourier Transform: Parseval and Inversion

This module formalizes the orthogonality relation (Parseval / Moyal energy identity) and weak,
almost-everywhere, and pointwise reconstruction formulas for the Short-Time Quaternion Quadratic
Phase Fourier Transform (STQQPFT) from Section 4.1 of Bivek Gupta and Amit K. Verma, *Short time
quaternion quadratic phase Fourier transform and its uncertainty principles*
(`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.stronglyMeasurable_stqqpftFun`,
  `Papers.arxiv_2204_09017.memLp_stqqpftFun_prod`: joint strong measurability and `L²(ℝ² × ℝ²)`
  integrability of the STQQPFT.
* `Papers.arxiv_2204_09017.norm_sq_stqqpftFun`,
  `Papers.arxiv_2204_09017.parseval_stqqpftFun`,
  `Papers.arxiv_2204_09017.parseval_stqqpftFun_same_window`,
  `Papers.arxiv_2204_09017.parseval_stqqpftFun_same_signal`: orthogonality / inner product
  relation and Moyal energy identity on `ℝ² × ℝ²` (Theorem 4.3 and Remark
  `\eqref{P5eqn36}`–`\eqref{P5eqn37}`).
* `Papers.arxiv_2204_09017.stqqpftInvFun`,
  `Papers.arxiv_2204_09017.stqqpft_weak_inversion`,
  `Papers.arxiv_2204_09017.stqqpft_inversion_ae`,
  `Papers.arxiv_2204_09017.stqqpft_inversion_of_continuous`: weak, almost-everywhere, and
  pointwise reconstruction formulas for the STQQPFT (Theorem 4.4).

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Section 4.1:
* Theorem 4.3 (`\label{P5Theo4.3}`, `\eqref{P5eqn36}`) & Remark (`\eqref{P5eqn37}`):
  `parseval_stqqpftFun`, `parseval_stqqpftFun_same_window`, `parseval_stqqpftFun_same_signal`,
  `norm_sq_stqqpftFun`.
* Theorem 4.4 (`\label{P5Theo4.4}`): `stqqpftInvFun`, `stqqpft_weak_inversion`,
  `stqqpft_inversion_ae`, `stqqpft_inversion_of_continuous`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

private lemma coe_mul_comm'' (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma re_smul_quat (r : ℝ) (q : ℍ) : (r • q).re = r * q.re := rfl

private lemma integrable_norm_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private noncomputable def quatReCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q : ℍ ↦ q.re, map_add' := fun p q ↦ by simp, map_smul' := fun r q ↦ by simp }
    1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg q)
      have hnq : Quaternion.normSq q = ‖q‖ ^ 2 := by
        rw [Quaternion.normSq_eq_norm_mul_self, sq]
      have hdef := Quaternion.normSq_def' q
      change q.re ^ 2 ≤ ‖q‖ ^ 2
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

private lemma abs_re_le_norm' (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have h := quatReCLM.le_opNorm q
  have hn : ‖quatReCLM‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa [quatReCLM, Real.norm_eq_abs] using h.trans (mul_le_of_le_one_left (norm_nonneg q) hn)

private noncomputable def quatStarCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := star,
      map_add' := star_add,
      map_smul' := fun r q ↦ by
        rw [RingHom.id_apply, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, star_mul,
          Quaternion.star_coe, coe_mul_comm''] }
    1 fun q ↦ by
      change ‖star q‖ ≤ 1 * ‖q‖
      rw [one_mul, Quaternion.norm_star]

private noncomputable def quatCoeCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun r : ℝ ↦ (r : ℍ),
      map_add' := fun a b ↦ Quaternion.coe_add a b,
      map_smul' := fun r a ↦ by simp [Quaternion.coe_mul_eq_smul] }
    1 fun r ↦ by
      change ‖(r : ℍ)‖ ≤ 1 * ‖r‖
      rw [one_mul, Quaternion.norm_coe]

private lemma measurePreserving_sub_left' (x : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin 2) ↦ x - t) volume volume := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ x - t) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) ∘ (fun t ↦ t - x) := by
    funext t; simp [Function.comp_apply, neg_sub]
  rw [heq]
  exact (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume x)

private lemma integral_sub_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (t : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (t - x) = ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (t - x)) = fun x ↦ f (-(x - t)) := by
    funext x; rw [neg_sub]
  rw [heq, integral_sub_right_eq_self (μ := volume) (fun x ↦ f (-x)) t, integral_neg_eq_self]

private lemma memLp_sub_right' {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin 2) → E} {p : ℝ≥0∞} (hg : MemLp g p volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun t ↦ g (t - x)) p volume :=
  hg.comp_measurePreserving (measurePreserving_sub_right volume x)

private lemma memLp_sub_left' {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin 2) → E} {p : ℝ≥0∞} (hg : MemLp g p volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun t ↦ g (x - t)) p volume :=
  hg.comp_measurePreserving (measurePreserving_sub_left' x)

private lemma integrable_mul_star_sub' {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t ↦ f t * star (g (t - x))) volume :=
  hf.integrable_mul (memLp_sub_right' hg x).star

private lemma memLp_mul_star_sub_two {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g ∞ volume) (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun t ↦ f t * star (g (t - x))) 2 volume := by
  have hg_inf : MemLp (fun t ↦ star (g (t - x))) ∞ volume := (memLp_sub_right' hg x).star
  set C : ℝ := (eLpNormEssSup (fun t ↦ star (g (t - x))) volume).toReal
  have hfin : eLpNormEssSup (fun t ↦ star (g (t - x))) volume ≠ ∞ := by
    have h := hg_inf.eLpNorm_ne_top
    rw [eLpNorm_exponent_top hg_inf.aestronglyMeasurable] at h
    exact h
  have hae : ∀ᵐ t ∂volume, ‖f t * star (g (t - x))‖ ≤ ‖C • f t‖ := by
    have hae_ess : ∀ᵐ t ∂volume,
        ‖star (g (t - x))‖ₑ ≤ eLpNormEssSup (fun t ↦ star (g (t - x))) volume := by
      rw [eLpNormEssSup_eq_essSup_eNorm]
      exact ae_le_essSup
    filter_upwards [hae_ess] with t ht
    have hle : ‖star (g (t - x))‖ ≤ C := by
      have h1 := ENNReal.toReal_mono hfin ht
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    rw [norm_mul, mul_comm, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact (hf.const_smul C).of_le
    (hf.aestronglyMeasurable.mul hg_inf.aestronglyMeasurable) hae

private lemma integrable_stqqpft_kernel' (Λ₁ Λ₂ : QPFTParams)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)) volume := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfg : Integrable (fun t ↦ f t * star (g (t - x))) volume :=
    integrable_mul_star_sub' hf hg x
  have hcontI : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelI Λ₁ (t 0) (ξ 0) :=
    (continuous_kernelI Λ₁).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      continuous_const)
  have hcontJ : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelJ Λ₂ (t 1) (ξ 1) :=
    (continuous_kernelJ Λ₂).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).prodMk
      continuous_const)
  refine (hfg.norm.const_mul (1 / (2 * Real.pi))).mono'
    ((hcontI.aestronglyMeasurable.mul hfg.aestronglyMeasurable).mul
      hcontJ.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_kernelI, norm_kernelJ, mul_right_comm,
    one_div_mul_one_div, Real.mul_self_sqrt hpi.le]

/-! ### 1. Inner Product Relation and Moyal Energy Identity (Theorem 4.3) -/

/-- Joint strong measurability of `(x, ξ) ↦ stqqpftFun Λ₁ Λ₂ g f x ξ` on `ℝ² × ℝ²`. -/
theorem stronglyMeasurable_stqqpftFun (Λ₁ Λ₂ : QPFTParams)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume) :
    StronglyMeasurable (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)) := by
  let f' := hf.aestronglyMeasurable.mk f
  let g' := hg.aestronglyMeasurable.mk g
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hsm_prod : StronglyMeasurable
      (fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦
        kernelI Λ₁ (p.2 0) (p.1.2 0) * (f' p.2 * star (g' (p.2 - p.1.1))) *
          kernelJ Λ₂ (p.2 1) (p.1.2 1)) := by
    have hm0 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have hm1 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    have hI : StronglyMeasurable fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ kernelI Λ₁ (p.2 0) (p.1.2 0) :=
      (continuous_kernelI Λ₁).stronglyMeasurable.comp_measurable
        ((hm0.comp measurable_snd).prodMk (hm0.comp (measurable_snd.comp measurable_fst)))
    have hJ : StronglyMeasurable fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ kernelJ Λ₂ (p.2 1) (p.1.2 1) :=
      (continuous_kernelJ Λ₂).stronglyMeasurable.comp_measurable
        ((hm1.comp measurable_snd).prodMk (hm1.comp (measurable_snd.comp measurable_fst)))
    have hsub : Measurable fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ p.2 - p.1.1 :=
      measurable_snd.sub (measurable_fst.comp measurable_fst)
    exact (hI.mul ((hf'_sm.comp_measurable measurable_snd).mul
      (continuous_star.comp_stronglyMeasurable
        (hg'_sm.comp_measurable hsub)))).mul hJ
  have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ (t 0) (p.2 0) * (f' t * star (g' (t - p.1))) *
          kernelJ Λ₂ (t 1) (p.2 1)) :=
    hsm_prod.integral_prod_right'
  have heq : Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) =
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ∫ t : EuclideanSpace ℝ (Fin 2),
          kernelI Λ₁ (t 0) (p.2 0) * (f' t * star (g' (t - p.1))) *
            kernelJ Λ₂ (t 1) (p.2 1) := by
    funext p
    dsimp only [Function.uncurry]
    rw [stqqpftFun_def]
    refine integral_congr_ae ?_
    have hg_ae := (measurePreserving_sub_right volume p.1).quasiMeasurePreserving.ae_eq_comp
      hg.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hg_ae] with t hft hgt
    dsimp only [Function.comp_apply] at hgt
    rw [hft, hgt]
  rwa [heq]

private lemma quasiMeasurePreserving_prod_sub_swap :
    QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 - p.1)
      (volume.prod volume) volume := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 - p.1) =
      Prod.snd ∘ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (z.1, -z.1 + z.2)) := by
    funext p; simp [Function.comp_apply, sub_eq_neg_add]
  rw [heq]
  exact Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_prod_neg_add volume volume).quasiMeasurePreserving

private lemma integrable_norm_sq_mul_star_sub_prod
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖f p.2 * star (g (p.2 - p.1))‖ ^ 2) (volume.prod volume) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖f p.2 * star (g (p.2 - p.1))‖ ^ 2) =
      fun p ↦ ‖f p.2‖ ^ 2 * ‖g (p.2 - p.1)‖ ^ 2 := by
    funext p; rw [norm_mul, Quaternion.norm_star, mul_pow]
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖f p.2‖ ^ 2 * ‖g (p.2 - p.1)‖ ^ 2) (volume.prod volume) := by
    have hf2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖f p.2‖ ^ 2)
        (volume.prod volume) :=
      ((hf.aestronglyMeasurable.comp_snd).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    have hg2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖g (p.2 - p.1)‖ ^ 2)
        (volume.prod volume) :=
      (((hg.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_prod_sub_swap).norm.aemeasurable.pow_const
        2).aestronglyMeasurable)
    exact hf2.mul hg2
  refine integrable_prod_iff' hmeas |>.2 ⟨Eventually.of_forall fun t ↦ ?_, ?_⟩
  · have h1 := (integrable_norm_sq_of_memLp_two (memLp_sub_left' hg.memLp_two t)).const_mul
      (‖f t‖ ^ 2)
    exact h1.congr (ae_of_all _ fun _ ↦ rfl)
  · have h2 : (fun t : EuclideanSpace ℝ (Fin 2) ↦
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖‖f t‖ ^ 2 * ‖g (t - x)‖ ^ 2‖) =
        fun t ↦ ‖f t‖ ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
      funext t
      have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖‖f t‖ ^ 2 * ‖g (t - x)‖ ^ 2‖) =
          fun x ↦ ‖f t‖ ^ 2 * ‖g (t - x)‖ ^ 2 := by
        funext x; rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [this, integral_const_mul, integral_sub_left_eq_self (fun x ↦ ‖g x‖ ^ 2) t]
    rw [h2]
    exact (integrable_norm_sq_of_memLp_two hf).mul_const _

private lemma memLp_mul_star_sub_prod_two
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    MemLp
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        f p.2 * star (g (p.2 - p.1))) 2 (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        f p.2 * star (g (p.2 - p.1))) (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_snd).mul
      (continuous_star.comp_aestronglyMeasurable
        (hg.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_prod_sub_swap))
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 (integrable_norm_sq_mul_star_sub_prod hg hf)

private lemma integrable_norm_sq_stqqpftFun_prod (Λ₁ Λ₂ : QPFTParams)
    (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2) (volume.prod volume) := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hslice (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ 2 =
        (1 / |Λ₁.B * Λ₂.B|) * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ 2 := by
    have hpars := norm_sq_qqpftFun Λ₁ Λ₂ hB₁ hB₂
      (integrable_mul_star_sub' hf hg.memLp_two x) (memLp_mul_star_sub_two hf hg.memLp_top x)
    simp_rw [← stqqpftFun_eq_qqpftFun] at hpars
    rw [hpars, ← mul_assoc, one_div_mul_cancel hB.ne', one_mul]
  have hprod_int := integrable_norm_sq_mul_star_sub_prod hg hf
  have hsm : AEStronglyMeasurable (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f))
      (volume.prod volume) :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.memLp_two hf).aestronglyMeasurable
  refine (integrable_prod_iff
    (hsm.norm.aemeasurable.pow_const 2).aestronglyMeasurable).2
    ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have h1 := integrable_norm_sq_of_memLp_two
      (memLp_qqpftFun_two Λ₁ Λ₂ hB₁ hB₂ (integrable_mul_star_sub' hf hg.memLp_two x)
        (memLp_mul_star_sub_two hf hg.memLp_top x))
    simpa [stqqpftFun_eq_qqpftFun] using h1
  · have h2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y : EuclideanSpace ℝ (Fin 2),
          ‖‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) (x, y)‖ ^ 2‖) =
        fun x ↦ (1 / |Λ₁.B * Λ₂.B|) * ∫ t, ‖f t * star (g (t - x))‖ ^ 2 := by
      funext x
      have : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) (x, y)‖ ^ 2‖) =
          fun y ↦ ‖stqqpftFun Λ₁ Λ₂ g f x y‖ ^ 2 := by
        funext y; dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [this, hslice x]
    rw [h2]
    exact hprod_int.integral_prod_left.const_mul _

/-- Square-integrability of `Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)` on `ℝ² × ℝ²`. -/
theorem memLp_stqqpftFun_prod (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    MemLp (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)) 2 (volume.prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.memLp_two hf).aestronglyMeasurable).2
    (integrable_norm_sq_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg hf)

/-- **Moyal energy identity on `ℝ² × ℝ²`** (Remark (3) to Theorem 4.3, `\eqref{P5eqn37}`):
for a QWF `g` and `f ∈ L²(ℝ², ℍ)`,
`∫ p : ℝ² × ℝ², ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 =`
`(1 / |B₁ B₂|) * (∫ t, ‖f t‖ ^ 2) * (∫ x, ‖g x‖ ^ 2)`.
-/
theorem norm_sq_stqqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2 =
      (1 / |Λ₁.B * Λ₂.B|) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2) := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hst_int := integrable_norm_sq_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg hf
  have hprod_int := integrable_norm_sq_mul_star_sub_prod hg hf
  have hslice (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ 2 =
        (1 / |Λ₁.B * Λ₂.B|) * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ 2 := by
    have hpars := norm_sq_qqpftFun Λ₁ Λ₂ hB₁ hB₂
      (integrable_mul_star_sub' hf hg.memLp_two x) (memLp_mul_star_sub_two hf hg.memLp_top x)
    simp_rw [← stqqpftFun_eq_qqpftFun] at hpars
    rw [hpars, ← mul_assoc, one_div_mul_cancel hB.ne', one_mul]
  calc ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖stqqpftFun Λ₁ Λ₂ g f p.1 p.2‖ ^ 2
      = ∫ x : EuclideanSpace ℝ (Fin 2),
          ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ^ 2 :=
        integral_prod _ hst_int
    _ = ∫ x : EuclideanSpace ℝ (Fin 2),
          (1 / |Λ₁.B * Λ₂.B|) * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ 2 := by
        simp_rw [hslice]
    _ = (1 / |Λ₁.B * Λ₂.B|) * ∫ x : EuclideanSpace ℝ (Fin 2),
          ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ 2 :=
        integral_const_mul _ _
    _ = (1 / |Λ₁.B * Λ₂.B|) * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖f p.2 * star (g (p.2 - p.1))‖ ^ 2 := by
        congr 1; exact (integral_prod _ hprod_int).symm
    _ = (1 / |Λ₁.B * Λ₂.B|) * ∫ t : EuclideanSpace ℝ (Fin 2),
          ∫ x : EuclideanSpace ℝ (Fin 2), ‖f t * star (g (t - x))‖ ^ 2 := by
        congr 1
        have hswap := integral_prod_swap (μ := volume) (ν := volume)
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖f p.2 * star (g (p.2 - p.1))‖ ^ 2)
        have hp2 := integral_prod
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖f z.swap.2 * star (g (z.swap.2 - z.swap.1))‖ ^ 2)
          ((Measure.measurePreserving_swap.integrable_comp_emb
            (Homeomorph.prodComm _ _).measurableEmbedding).2 hprod_int)
        rw [← Measure.volume_eq_prod] at hswap hp2
        rw [← hswap, hp2]
        dsimp only [Prod.swap]
    _ = (1 / |Λ₁.B * Λ₂.B|) * ∫ t : EuclideanSpace ℝ (Fin 2),
          ‖f t‖ ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
        congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f t * star (g (t - x))‖ ^ 2) =
            fun x ↦ ‖f t‖ ^ 2 * ‖g (t - x)‖ ^ 2 := by
          funext x; rw [norm_mul, Quaternion.norm_star, mul_pow]
        dsimp only
        rw [heq, integral_const_mul, integral_sub_left_eq_self (fun x ↦ ‖g x‖ ^ 2) t]
    _ = (1 / |Λ₁.B * Λ₂.B|) *
          (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
          (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2) := by
        rw [integral_mul_const, mul_assoc]

private lemma parseval_stqqpftFun_slice (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g₁ g₂ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg₁ : IsQuatWindowFun g₁) (hg₂ : IsQuatWindowFun g₂)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (stqqpftFun Λ₁ Λ₂ g₁ f₁ x ξ * star (stqqpftFun Λ₁ Λ₂ g₂ f₂ x ξ)).re =
      (1 / |Λ₁.B * Λ₂.B|) *
        ∫ t : EuclideanSpace ℝ (Fin 2),
          (f₁ t * star (g₁ (t - x)) * star (f₂ t * star (g₂ (t - x)))).re := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have h1 := memLp_qqpftFun_two Λ₁ Λ₂ hB₁ hB₂ (integrable_mul_star_sub' hf₁ hg₁.memLp_two x)
    (memLp_mul_star_sub_two hf₁ hg₁.memLp_top x)
  have h2 := memLp_qqpftFun_two Λ₁ Λ₂ hB₁ hB₂ (integrable_mul_star_sub' hf₂ hg₂.memLp_two x)
    (memLp_mul_star_sub_two hf₂ hg₂.memLp_top x)
  have hpars := parseval_qqpftFun Λ₁ Λ₂ hB₁ hB₂
    (integrable_mul_star_sub' hf₁ hg₁.memLp_two x) (memLp_mul_star_sub_two hf₁ hg₁.memLp_top x)
    (integrable_mul_star_sub' hf₂ hg₂.memLp_two x) (memLp_mul_star_sub_two hf₂ hg₂.memLp_top x)
  rw [realQuatInner_eq_integral_re (memLp_mul_star_sub_two hf₁ hg₁.memLp_top x)
        (memLp_mul_star_sub_two hf₂ hg₂.memLp_top x),
      realQuatInner_eq_integral_re h1 h2] at hpars
  simp_rw [← stqqpftFun_eq_qqpftFun] at hpars
  rw [hpars, ← mul_assoc, one_div_mul_cancel hB.ne', one_mul]

private lemma integral_re_mul_star_sub_inner
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg₁ : IsQuatWindowFun g₁) (hg₂ : IsQuatWindowFun g₂)
    (q₁ q₂ : ℍ) (t : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      (q₁ * star (g₁ (t - x)) * star (q₂ * star (g₂ (t - x)))).re =
    (q₁ * Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x)) *
      star q₂).re := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (q₁ * star (g₁ (t - x)) * star (q₂ * star (g₂ (t - x)))).re) =
      fun x ↦ (q₁ * (star (g₁ (t - x)) * star (star (g₂ (t - x)))) * star q₂).re := by
    funext x; rw [star_mul]; simp only [mul_assoc]
  rw [heq]
  let L : ℍ →L[ℝ] ℝ :=
    quatReCLM.comp ((ContinuousLinearMap.mul ℝ ℍ).flip (star q₂) |>.comp
      (ContinuousLinearMap.mul ℝ ℍ q₁))
  have hint_g : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ star (g₁ (t - x)) * star (star (g₂ (t - x))))
      volume :=
    ((memLp_sub_left' hg₁.memLp_two t).star).integrable_mul
      ((memLp_sub_left' hg₂.memLp_two t).star.star)
  have hcomm := L.integral_comp_comm hint_g
  dsimp only [L, quatReCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk] at hcomm
  have hshift : ∫ x : EuclideanSpace ℝ (Fin 2), star (g₁ (t - x)) * star (star (g₂ (t - x))) =
      Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x)) := by
    rw [Quaternion.quatL2Inner_def]
    exact integral_sub_left_eq_self (fun x ↦ star (g₁ x) * star (star (g₂ x))) t
  rw [hshift] at hcomm
  exact hcomm

/-- **Orthogonality / inner product relation for STQQPFT** (Theorem 4.3, `\eqref{P5eqn36}`):
for QWFs `g₁, g₂` and `f₁, f₂ ∈ L²(ℝ², ℍ)`,
`realQuatInnerProd (uncurry (stqqpftFun Λ₁ Λ₂ g₁ f₁)) (uncurry (stqqpftFun Λ₁ Λ₂ g₂ f₂)) =`
`(1 / |B₁ B₂|) * realQuatInner (fun t ↦ f₁ t * quatL2Inner volume (star ∘ g₁) (star ∘ g₂)) f₂`.
-/
theorem parseval_stqqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g₁ g₂ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg₁ : IsQuatWindowFun g₁) (hg₂ : IsQuatWindowFun g₂)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) :
    realQuatInnerProd (Function.uncurry (stqqpftFun Λ₁ Λ₂ g₁ f₁))
        (Function.uncurry (stqqpftFun Λ₁ Λ₂ g₂ f₂)) =
      (1 / |Λ₁.B * Λ₂.B|) *
        realQuatInner
          (fun t ↦ f₁ t * Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x)))
          f₂ := by
  have hS1 := memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg₁ hf₁
  have hS2 := memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg₂ hf₂
  have hre_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (stqqpftFun Λ₁ Λ₂ g₁ f₁ p.1 p.2 * star (stqqpftFun Λ₁ Λ₂ g₂ f₂ p.1 p.2)).re)
      (volume.prod volume) :=
    quatReCLM.integrable_comp (hS1.integrable_mul hS2.star)
  have hp_re := integral_prod _ hre_int
  rw [← Measure.volume_eq_prod] at hp_re
  rw [realQuatInnerProd_eq_integral_re hS1 hS2]
  dsimp only [Function.uncurry]
  rw [hp_re]
  have h1 : (∫ x : EuclideanSpace ℝ (Fin 2),
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        (stqqpftFun Λ₁ Λ₂ g₁ f₁ x ξ * star (stqqpftFun Λ₁ Λ₂ g₂ f₂ x ξ)).re) =
      (1 / |Λ₁.B * Λ₂.B|) * ∫ x : EuclideanSpace ℝ (Fin 2),
        ∫ t : EuclideanSpace ℝ (Fin 2),
          (f₁ t * star (g₁ (t - x)) * star (f₂ t * star (g₂ (t - x)))).re := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      parseval_stqqpftFun_slice Λ₁ Λ₂ hB₁ hB₂ hg₁ hg₂ hf₁ hf₂ x)
  rw [h1]
  congr 1
  have hF1 := memLp_mul_star_sub_prod_two hg₁ hf₁
  have hF2 := memLp_mul_star_sub_prod_two hg₂ hf₂
  have hprod_re : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (f₁ p.2 * star (g₁ (p.2 - p.1)) * star (f₂ p.2 * star (g₂ (p.2 - p.1)))).re)
      (volume.prod volume) :=
    quatReCLM.integrable_comp (hF1.integrable_mul hF2.star)
  have hswap_re := integral_prod_swap (μ := volume) (ν := volume)
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (f₁ p.2 * star (g₁ (p.2 - p.1)) * star (f₂ p.2 * star (g₂ (p.2 - p.1)))).re)
  have hF_prod2 := integral_prod
    (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (f₁ z.swap.2 * star (g₁ (z.swap.2 - z.swap.1)) *
        star (f₂ z.swap.2 * star (g₂ (z.swap.2 - z.swap.1)))).re)
    ((Measure.measurePreserving_swap.integrable_comp_emb
      (Homeomorph.prodComm _ _).measurableEmbedding).2 hprod_re)
  rw [← Measure.volume_eq_prod] at hswap_re hF_prod2
  rw [← integral_prod _ hprod_re, ← Measure.volume_eq_prod, ← hswap_re, hF_prod2]
  dsimp only [Prod.swap]
  have h2 : (∫ t : EuclideanSpace ℝ (Fin 2),
      ∫ x : EuclideanSpace ℝ (Fin 2),
        (f₁ t * star (g₁ (t - x)) * star (f₂ t * star (g₂ (t - x)))).re) =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        (f₁ t * Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x)) *
          star (f₂ t)).re :=
    integral_congr_ae (ae_of_all _ fun t ↦
      integral_re_mul_star_sub_inner hg₁ hg₂ (f₁ t) (f₂ t) t)
  have hfc : MemLp (fun t ↦ f₁ t *
      Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x))) 2 volume :=
    hf₁.mul (memLp_top_const _)
  rw [h2, realQuatInner_eq_integral_re hfc hf₂]

/-- **Remark (1) to Theorem 4.3**: with the same QWF `g₁ = g₂ = g`,
`realQuatInnerProd (uncurry (stqqpftFun Λ₁ Λ₂ g f₁)) (uncurry (stqqpftFun Λ₁ Λ₂ g f₂)) =`
`(1 / |B₁ B₂|) * (∫ x, ‖g x‖ ^ 2) * realQuatInner f₁ f₂`. -/
theorem parseval_stqqpftFun_same_window (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) :
    realQuatInnerProd (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f₁))
        (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f₂)) =
      (1 / |Λ₁.B * Λ₂.B|) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2) *
        realQuatInner f₁ f₂ := by
  rw [parseval_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg hg hf₁ hf₂]
  have hinner : Quaternion.quatL2Inner volume (fun x ↦ star (g x)) (fun x ↦ star (g x)) =
      ((∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.quatL2Inner_def]
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ star (g x) * star (star (g x))) =
        fun x ↦ ((‖g x‖ ^ 2 : ℝ) : ℍ) := by
      funext x
      rw [star_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
    rw [heq]
    change ∫ x : EuclideanSpace ℝ (Fin 2), quatCoeCLM (‖g x‖ ^ 2) =
      quatCoeCLM (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2)
    exact quatCoeCLM.integral_comp_comm (integrable_norm_sq_of_memLp_two hg.memLp_two)
  simp_rw [hinner, ← coe_mul_comm'', Quaternion.coe_mul_eq_smul]
  change (1 / |Λ₁.B * Λ₂.B|) * realQuatInner ((∫ x, ‖g x‖ ^ 2 : ℝ) • f₁) f₂ = _
  rw [realQuatInner_eq_integral_re (hf₁.const_smul _) hf₂, realQuatInner_eq_integral_re hf₁ hf₂]
  dsimp only [Pi.smul_apply]
  have heq2 : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      (((∫ x, ‖g x‖ ^ 2 : ℝ) • f₁ t) * star (f₂ t)).re) =
      fun t ↦ (∫ x, ‖g x‖ ^ 2) * (f₁ t * star (f₂ t)).re := by
    funext t; rw [smul_mul_assoc, re_smul_quat]
  rw [heq2, integral_const_mul, mul_assoc]

private lemma realQuatInner_mul_const_right_self
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (c : ℍ) :
    realQuatInner (fun t ↦ f t * c) f = c.re * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 := by
  have hfc : MemLp (fun t ↦ f t * c) 2 volume := hf.mul (memLp_top_const c)
  rw [realQuatInner_eq_integral_re hfc hf]
  have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ (f t * c * star (f t)).re) =
      fun t ↦ c.re * ‖f t‖ ^ 2 := by
    funext t
    rw [re_mul_comm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      ← sq, Quaternion.coe_mul_eq_smul, re_smul_quat, mul_comm]
  rw [heq, integral_const_mul]

/-- **Remark (2) to Theorem 4.3**: with the same signal `f₁ = f₂ = f`,
`realQuatInnerProd (uncurry (stqqpftFun Λ₁ Λ₂ g₁ f)) (uncurry (stqqpftFun Λ₁ Λ₂ g₂ f)) =`
`(1 / |B₁ B₂|) * (∫ t, ‖f t‖ ^ 2) * realQuatInner g₁ g₂`. -/
theorem parseval_stqqpftFun_same_signal (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g₁ g₂ f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg₁ : IsQuatWindowFun g₁) (hg₂ : IsQuatWindowFun g₂)
    (hf : MemLp f 2 volume) :
    realQuatInnerProd (Function.uncurry (stqqpftFun Λ₁ Λ₂ g₁ f))
        (Function.uncurry (stqqpftFun Λ₁ Λ₂ g₂ f)) =
      (1 / |Λ₁.B * Λ₂.B|) * (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
        realQuatInner g₁ g₂ := by
  rw [parseval_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg₁ hg₂ hf hf,
    realQuatInner_mul_const_right_self hf,
    realQuatInner_eq_integral_re hg₁.memLp_two hg₂.memLp_two]
  have hcre : (Quaternion.quatL2Inner volume (fun x ↦ star (g₁ x)) (fun x ↦ star (g₂ x))).re =
      ∫ x : EuclideanSpace ℝ (Fin 2), (g₁ x * star (g₂ x)).re := by
    rw [Quaternion.quatL2Inner_def]
    change quatReCLM (∫ x : EuclideanSpace ℝ (Fin 2), star (g₁ x) * star (star (g₂ x))) = _
    have hint_gg : Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ star (g₁ x) * star (star (g₂ x))) volume :=
      hg₁.memLp_two.star.integrable_mul hg₂.memLp_two.star.star
    rw [← quatReCLM.integral_comp_comm hint_gg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [quatReCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hre_star : (g₂ x * star (g₁ x)).re = (g₁ x * star (g₂ x)).re := by
      rw [← Quaternion.re_star (g₁ x * star (g₂ x)), star_mul, star_star]
    rw [star_star, re_mul_comm, hre_star]
  rw [hcre, mul_comm (∫ x : EuclideanSpace ℝ (Fin 2), (g₁ x * star (g₂ x)).re), mul_assoc]

/-! ### 2. Reconstruction Formula for STQQPFT (Theorem 4.4) -/

/-- Inverse STQQPFT reconstruction integral (Theorem 4.4):
`(|B₁ B₂| / ‖g‖_{L²}²) *`
`∫∫ star (K^i_{Λ₁}(t₁, ξ₁)) * S(x, ξ) * star (K^j_{Λ₂}(t₂, ξ₂)) * g(t - x) dx dξ`.
-/
def stqqpftInvFun (Λ₁ Λ₂ : QPFTParams) (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ((|Λ₁.B * Λ₂.B| / ∫ y : EuclideanSpace ℝ (Fin 2), ‖g y‖ ^ 2 : ℝ) : ℍ) *
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
        star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)

private lemma norm_star_kernelI_le_one (Λ : QPFTParams) (t ξ : ℝ) :
    ‖star (kernelI Λ t ξ)‖ ≤ 1 := by
  rw [Quaternion.norm_star, norm_kernelI]
  exact div_le_one_of_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])) (Real.sqrt_nonneg _)

private lemma norm_star_kernelJ_le_one (Λ : QPFTParams) (t ξ : ℝ) :
    ‖star (kernelJ Λ t ξ)‖ ≤ 1 := by
  rw [Quaternion.norm_star, norm_kernelJ]
  exact div_le_one_of_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])) (Real.sqrt_nonneg _)

private lemma quasiMeasurePreserving_sub_fst (t : EuclideanSpace ℝ (Fin 2)) :
    QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ t - p.1)
      (volume.prod volume) volume :=
  (measurePreserving_sub_left' t).quasiMeasurePreserving.comp
    Measure.quasiMeasurePreserving_fst

private lemma quasiMeasurePreserving_triple_sub :
    QuasiMeasurePreserving
      (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ q.2 - q.1.1)
      ((volume.prod volume).prod volume) volume :=
  quasiMeasurePreserving_prod_sub_swap.comp
    (Measure.quasiMeasurePreserving_fst.prodMap
      (MeasurePreserving.id volume).quasiMeasurePreserving)

private lemma ae_norm_le_toReal_eLpNorm_top {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : MemLp g ∞ volume) :
    ∀ᵐ y ∂volume, ‖g y‖ ≤ (eLpNorm g ∞ volume).toReal := by
  have hae_ess : ∀ᵐ y ∂volume, ‖g y‖ₑ ≤ eLpNormEssSup g volume := by
    rw [eLpNormEssSup_eq_essSup_eNorm]
    exact ae_le_essSup
  filter_upwards [hae_ess] with y hy
  rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hy
  exact (ENNReal.ofReal_le_iff_le_toReal hg.eLpNorm_ne_top).1 (by simpa [ofReal_norm] using hy)

private lemma integrable_norm_mul_norm_sub_fst
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g)
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (hS₁ : Integrable (Function.uncurry S) (volume.prod volume))
    (t : EuclideanSpace ℝ (Fin 2)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖S p.1 p.2‖ * ‖g (t - p.1)‖) (volume.prod volume) := by
  set C : ℝ := (eLpNorm g ∞ volume).toReal
  refine (hS₁.norm.const_mul C).mono'
    (hS₁.aestronglyMeasurable.norm.mul
      (hg.memLp_two.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_fst t))) ?_
  filter_upwards [(quasiMeasurePreserving_sub_fst t).ae
    (ae_norm_le_toReal_eLpNorm_top hg.memLp_top)] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖S p.1 p.2‖ * ‖g (t - p.1)‖
      ≤ ‖S p.1 p.2‖ * C := by gcongr
    _ = C * ‖Function.uncurry S p‖ := by rw [mul_comm]; rfl

private lemma integrable_norm_mul_norm_sq_sub_fst
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g)
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (hS₁ : Integrable (Function.uncurry S) (volume.prod volume))
    (t : EuclideanSpace ℝ (Fin 2)) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2) (volume.prod volume) := by
  set C : ℝ := (eLpNorm g ∞ volume).toReal
  refine (hS₁.norm.const_mul (C ^ 2)).mono'
    (hS₁.aestronglyMeasurable.norm.mul
      ((hg.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_fst t)).norm.aemeasurable.pow_const
        2).aestronglyMeasurable) ?_
  filter_upwards [(quasiMeasurePreserving_sub_fst t).ae
    (ae_norm_le_toReal_eLpNorm_top hg.memLp_top)] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  have hsq_le : ‖g (t - p.1)‖ ^ 2 ≤ C ^ 2 := by gcongr
  calc ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2
      ≤ ‖S p.1 p.2‖ * C ^ 2 := by gcongr
    _ = C ^ 2 * ‖Function.uncurry S p‖ := by rw [mul_comm]; rfl

private lemma integrable_stqqpft_inversion_slice (Λ₁ Λ₂ : QPFTParams)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g)
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (hS₁ : Integrable (Function.uncurry S) (volume.prod volume))
    (t : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
        star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)) (volume.prod volume) := by
  set C : ℝ := (eLpNorm g ∞ volume).toReal
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
          star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)) (volume.prod volume) := by
    have hI : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        star (kernelI Λ₁ (t 0) (p.2 0)) :=
      continuous_star.comp ((continuous_kernelI Λ₁).comp
        (continuous_const.prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd)))
    have hJ : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        star (kernelJ Λ₂ (t 1) (p.2 1)) :=
      continuous_star.comp ((continuous_kernelJ Λ₂).comp
        (continuous_const.prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd)))
    exact ((hI.aestronglyMeasurable.mul hS₁.aestronglyMeasurable).mul hJ.aestronglyMeasurable).mul
      (hg.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_fst t))
  refine (hS₁.norm.const_mul C).mono' hmeas ?_
  filter_upwards [(quasiMeasurePreserving_sub_fst t).ae
    (ae_norm_le_toReal_eLpNorm_top hg.memLp_top)] with p hp
  have hkI := norm_star_kernelI_le_one Λ₁ (t 0) (p.2 0)
  have hkJ := norm_star_kernelJ_le_one Λ₂ (t 1) (p.2 1)
  calc ‖star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
          star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)‖
      = ‖star (kernelI Λ₁ (t 0) (p.2 0))‖ * ‖S p.1 p.2‖ *
          ‖star (kernelJ Λ₂ (t 1) (p.2 1))‖ * ‖g (t - p.1)‖ := by
        simp only [norm_mul]
    _ ≤ 1 * ‖S p.1 p.2‖ * 1 * C := by gcongr
    _ = C * ‖Function.uncurry S p‖ := by
        rw [one_mul, mul_one, mul_comm]; rfl

private lemma memLp_stqqpftInvFun (Λ₁ Λ₂ : QPFTParams)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g)
    {S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (hS₁ : Integrable (Function.uncurry S) (volume.prod volume)) :
    MemLp (stqqpftInvFun Λ₁ Λ₂ g S) 2 volume := by
  set c : ℝ := |Λ₁.B * Λ₂.B| / ∫ y : EuclideanSpace ℝ (Fin 2), ‖g y‖ ^ 2
  have hsm_inv : StronglyMeasurable (stqqpftInvFun Λ₁ Λ₂ g S) := by
    let S' := hS₁.aestronglyMeasurable.mk (Function.uncurry S)
    let g' := hg.memLp_two.aestronglyMeasurable.mk g
    have hS'_sm : StronglyMeasurable S' := hS₁.aestronglyMeasurable.stronglyMeasurable_mk
    have hg'_sm : StronglyMeasurable g' := hg.memLp_two.aestronglyMeasurable.stronglyMeasurable_mk
    have hsm_prod : StronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
          star (kernelI Λ₁ (q.1 0) (q.2.2 0)) * S' q.2 *
            star (kernelJ Λ₂ (q.1 1) (q.2.2 1)) * g' (q.1 - q.2.1)) := by
      have hm0 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      have hm1 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
      have hI : StronglyMeasurable
          fun q : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            star (kernelI Λ₁ (q.1 0) (q.2.2 0)) :=
        continuous_star.comp_stronglyMeasurable
          ((continuous_kernelI Λ₁).stronglyMeasurable.comp_measurable
            ((hm0.comp measurable_fst).prodMk
              (hm0.comp (measurable_snd.comp measurable_snd))))
      have hJ : StronglyMeasurable
          fun q : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            star (kernelJ Λ₂ (q.1 1) (q.2.2 1)) :=
        continuous_star.comp_stronglyMeasurable
          ((continuous_kernelJ Λ₂).stronglyMeasurable.comp_measurable
            ((hm1.comp measurable_fst).prodMk
              (hm1.comp (measurable_snd.comp measurable_snd))))
      have hsub : Measurable
          fun q : EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
            q.1 - q.2.1 :=
        measurable_fst.sub (measurable_fst.comp measurable_snd)
      exact ((hI.mul (hS'_sm.comp_measurable measurable_snd)).mul hJ).mul
        (hg'_sm.comp_measurable hsub)
    have hsm_int : StronglyMeasurable
        (fun t : EuclideanSpace ℝ (Fin 2) ↦
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            star (kernelI Λ₁ (t 0) (p.2 0)) * S' p *
              star (kernelJ Λ₂ (t 1) (p.2 1)) * g' (t - p.1)) :=
      hsm_prod.integral_prod_right'
    have heq : stqqpftInvFun Λ₁ Λ₂ g S =
        fun t : EuclideanSpace ℝ (Fin 2) ↦
          (c : ℍ) * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            star (kernelI Λ₁ (t 0) (p.2 0)) * S' p *
              star (kernelJ Λ₂ (t 1) (p.2 1)) * g' (t - p.1) := by
      funext t
      dsimp only [stqqpftInvFun, c]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hS₁.aestronglyMeasurable.ae_eq_mk,
        (quasiMeasurePreserving_sub_fst t).ae hg.memLp_two.aestronglyMeasurable.ae_eq_mk]
        with p hSp hgp
      dsimp only [Function.uncurry] at hSp
      rw [hSp, hgp]
    rw [heq]
    exact continuous_const.stronglyMeasurable.mul hsm_int
  have hjoint_sq : Integrable
      (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦
        ‖S q.1.1 q.1.2‖ * ‖g (q.2 - q.1.1)‖ ^ 2)
      ((volume.prod volume).prod volume) := by
    have hqmp_r : QuasiMeasurePreserving
        (fun r : EuclideanSpace ℝ (Fin 2) ×
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ r.1 - r.2.1)
        (volume.prod (volume.prod volume)) volume :=
      quasiMeasurePreserving_triple_sub.comp
        Measure.measurePreserving_swap.quasiMeasurePreserving
    have hmeas_swap : AEStronglyMeasurable
        (fun r : EuclideanSpace ℝ (Fin 2) ×
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
          ‖S r.2.1 r.2.2‖ * ‖g (r.1 - r.2.1)‖ ^ 2)
        (volume.prod (volume.prod volume)) :=
      (hS₁.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hg.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
          hqmp_r).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    have hint_swap : Integrable
        (fun r : EuclideanSpace ℝ (Fin 2) ×
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
          ‖S r.2.1 r.2.2‖ * ‖g (r.1 - r.2.1)‖ ^ 2)
        (volume.prod (volume.prod volume)) := by
      refine integrable_prod_iff' hmeas_swap |>.2 ⟨Eventually.of_forall fun p ↦ ?_, ?_⟩
      · have h1 := (integrable_norm_sq_of_memLp_two (memLp_sub_right' hg.memLp_two p.1)).const_mul
          ‖S p.1 p.2‖
        exact h1.congr (ae_of_all _ fun _ ↦ rfl)
      · have hinner : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ∫ y : EuclideanSpace ℝ (Fin 2),
                ‖‖S p.1 p.2‖ * ‖g (y - p.1)‖ ^ 2‖) =
            fun p ↦ ‖Function.uncurry S p‖ *
              ∫ y : EuclideanSpace ℝ (Fin 2), ‖g y‖ ^ 2 := by
          funext p
          have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
              ‖‖S p.1 p.2‖ * ‖g (y - p.1)‖ ^ 2‖) =
              fun y ↦ ‖S p.1 p.2‖ * ‖g (y - p.1)‖ ^ 2 := by
            funext y
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
          rw [h1, integral_const_mul,
            integral_sub_right_eq_self (μ := volume) (fun y ↦ ‖g y‖ ^ 2) p.1]
          rfl
        rw [hinner]
        exact hS₁.norm.mul_const _
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      (Homeomorph.prodComm _ _).measurableEmbedding).2 hint_swap
  have hpt_sq : ∀ t : EuclideanSpace ℝ (Fin 2),
      ‖stqqpftInvFun Λ₁ Λ₂ g S t‖ ^ 2 ≤
        c ^ 2 * (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖) *
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2 := by
    intro t
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    dsimp only [stqqpftInvFun]
    change ‖(c : ℍ) * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
        star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)‖ ^ 2 ≤ _
    rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg hc_nn, mul_pow]
    have hnorm_le : ‖∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
            star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)‖ ≤
        ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖ * ‖g (t - p.1)‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_norm_mul_norm_sub_fst hg hS₁ t) (ae_of_all _ fun p ↦ ?_))
      have hkI := norm_star_kernelI_le_one Λ₁ (t 0) (p.2 0)
      have hkJ := norm_star_kernelJ_le_one Λ₂ (t 1) (p.2 1)
      calc ‖star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
              star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)‖
          = ‖star (kernelI Λ₁ (t 0) (p.2 0))‖ * ‖S p.1 p.2‖ *
              ‖star (kernelJ Λ₂ (t 1) (p.2 1))‖ * ‖g (t - p.1)‖ := by
            simp only [norm_mul]
        _ ≤ 1 * ‖S p.1 p.2‖ * 1 * ‖g (t - p.1)‖ := by gcongr
        _ = ‖S p.1 p.2‖ * ‖g (t - p.1)‖ := by ring
    have hcs : (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖ * ‖g (t - p.1)‖) ^ 2 ≤
        (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖) *
        (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2) := by
      set A : ℝ := ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖S p.1 p.2‖
      set B : ℝ := ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖S p.1 p.2‖ * ‖g (t - p.1)‖
      set D : ℝ := ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2
      have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have hD_int := integrable_norm_mul_norm_sq_sub_fst hg hS₁ t
      have hB_int := integrable_norm_mul_norm_sub_fst hg hS₁ t
      have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * B + D := by
        intro s
        have hnn : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖S p.1 p.2‖ * (s - ‖g (t - p.1)‖) ^ 2 :=
          integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
        have hnn' : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            (s ^ 2 * ‖S p.1 p.2‖ - 2 * s * (‖S p.1 p.2‖ * ‖g (t - p.1)‖) +
              ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2) := by
          have hcongr : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ‖S p.1 p.2‖ * (s - ‖g (t - p.1)‖) ^ 2) =
              fun p ↦ s ^ 2 * ‖S p.1 p.2‖ - 2 * s * (‖S p.1 p.2‖ * ‖g (t - p.1)‖) +
                ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2 := by
            funext p; ring
          rwa [hcongr] at hnn
        have hA_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖S p.1 p.2‖) (volume.prod volume) := hS₁.norm
        have h1 := integral_add ((hA_int.const_mul (s ^ 2)).sub (hB_int.const_mul (2 * s))) hD_int
        have h2 := integral_sub (hA_int.const_mul (s ^ 2)) (hB_int.const_mul (2 * s))
        dsimp only [Pi.sub_apply] at h1
        rw [← Measure.volume_eq_prod] at h1 h2
        rw [h1, h2, integral_const_mul, integral_const_mul] at hnn'
        exact hnn'
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · have hB0 : B = 0 := by
          by_contra hB_ne
          have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
          have hq := hquad ((D + 1) / (2 * B))
          rw [← hA0] at hq
          have h2B : 2 * B ≠ 0 := by positivity
          have hcancel : 2 * ((D + 1) / (2 * B)) * B = D + 1 := by
            field_simp [hB_pos.ne']
          linarith
        rw [hB0, ← hA0]; norm_num
      · have hq := hquad (B / A)
        have hclear := mul_nonneg hA_nn hq
        have heq_alg : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + D) = A * D - B ^ 2 := by
          field_simp [hA_pos.ne']; ring
        rw [heq_alg] at hclear
        linarith
    have hsq1 : ‖∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          star (kernelI Λ₁ (t 0) (p.2 0)) * S p.1 p.2 *
            star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1)‖ ^ 2 ≤
        (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖S p.1 p.2‖ * ‖g (t - p.1)‖) ^ 2 :=
      sq_le_sq.2 (by
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    have h12 := mul_le_mul_of_nonneg_left (hsq1.trans hcs) (sq_nonneg c)
    have hassoc :
        c ^ 2 * ((∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖S p.1 p.2‖) *
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2) =
        (c ^ 2 * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖S p.1 p.2‖) *
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            ‖S p.1 p.2‖ * ‖g (t - p.1)‖ ^ 2 := by
      ring
    linarith
  refine (memLp_two_iff_integrable_sq_norm hsm_inv.aestronglyMeasurable).2 ?_
  refine ((hjoint_sq.integral_prod_right.const_mul
    (c ^ 2 * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖S p.1 p.2‖)).mono'
    (hsm_inv.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt_sq t

/-- **Weak reconstruction formula for the STQQPFT** (Theorem 4.4, weak form):
for a nontrivial QWF `g`, `f ∈ L²(ℝ², ℍ)` with `stqqpftFun Λ₁ Λ₂ g f ∈ L¹(ℝ² × ℝ², ℍ)`, and any
test signal `h ∈ L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)`,
`realQuatInner f h = realQuatInner (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)) h`. -/
theorem stqqpft_weak_inversion (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f h : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsNontrivialQuatWindowFun g)
    (hf : MemLp f 2 volume)
    (hS₁ : Integrable (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)) (volume.prod volume))
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    realQuatInner f h =
      realQuatInner (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)) h := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hg_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin 2), ‖g y‖ ^ 2 := hg.integral_norm_sq_pos
  set c : ℝ := |Λ₁.B * Λ₂.B| / ∫ y : EuclideanSpace ℝ (Fin 2), ‖g y‖ ^ 2
  have hpars := parseval_stqqpftFun_same_window Λ₁ Λ₂ hB₁ hB₂ hg.isQuatWindowFun hf hh₂
  have hrel : realQuatInner f h =
      c * realQuatInnerProd (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f))
        (Function.uncurry (stqqpftFun Λ₁ Λ₂ g h)) := by
    rw [hpars]; dsimp only [c]; field_simp [hB.ne', hg_pos.ne']
  rw [hrel]
  have hSf := memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg.isQuatWindowFun hf
  have hSh := memLp_stqqpftFun_prod Λ₁ Λ₂ hB₁ hB₂ hg.isQuatWindowFun hh₂
  rw [realQuatInnerProd_eq_integral_re hSf hSh]
  set C : ℝ := (eLpNorm g ∞ volume).toReal
  have hmeas_triple : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦
        (star (kernelI Λ₁ (q.2 0) (q.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2 *
          star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) * g (q.2 - q.1.1) * star (h q.2)).re)
      ((volume.prod volume).prod volume) := by
    have hI : Continuous fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ star (kernelI Λ₁ (q.2 0) (q.1.2 0)) :=
      continuous_star.comp ((continuous_kernelI Λ₁).comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
            (continuous_snd.comp continuous_fst))))
    have hJ : Continuous fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦ star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) :=
      continuous_star.comp ((continuous_kernelJ Λ₂).comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
            (continuous_snd.comp continuous_fst))))
    have hS_m : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 2) ↦ stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2)
        ((volume.prod volume).prod volume) :=
      hS₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hg_m : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 2) ↦ g (q.2 - q.1.1))
        ((volume.prod volume).prod volume) :=
      hg.isQuatWindowFun.memLp_two.aestronglyMeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_triple_sub
    have hh_m : AEStronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 2) ↦ star (h q.2))
        ((volume.prod volume).prod volume) :=
      continuous_star.comp_aestronglyMeasurable
        (hh₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact quatReCLM.continuous.comp_aestronglyMeasurable
      ((((hI.aestronglyMeasurable.mul hS_m).mul hJ.aestronglyMeasurable).mul hg_m).mul hh_m)
  have hint_triple : Integrable
      (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) ↦
        (star (kernelI Λ₁ (q.2 0) (q.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2 *
          star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) * g (q.2 - q.1.1) * star (h q.2)).re)
      ((volume.prod volume).prod volume) := by
    refine ((hS₁.norm.mul_prod hh₁.norm).const_mul C).mono' hmeas_triple ?_
    filter_upwards [quasiMeasurePreserving_triple_sub.ae
      (ae_norm_le_toReal_eLpNorm_top hg.isQuatWindowFun.memLp_top)] with q hq
    have hkI := norm_star_kernelI_le_one Λ₁ (q.2 0) (q.1.2 0)
    have hkJ := norm_star_kernelJ_le_one Λ₂ (q.2 1) (q.1.2 1)
    calc ‖(star (kernelI Λ₁ (q.2 0) (q.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2 *
            star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) * g (q.2 - q.1.1) * star (h q.2)).re‖
        ≤ ‖star (kernelI Λ₁ (q.2 0) (q.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2 *
            star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) * g (q.2 - q.1.1) * star (h q.2)‖ :=
          abs_re_le_norm' _
      _ = ‖star (kernelI Λ₁ (q.2 0) (q.1.2 0))‖ * ‖stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2‖ *
            ‖star (kernelJ Λ₂ (q.2 1) (q.1.2 1))‖ * ‖g (q.2 - q.1.1)‖ * ‖h q.2‖ := by
          simp only [norm_mul, Quaternion.norm_star]
      _ ≤ 1 * ‖stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2‖ * 1 * C * ‖h q.2‖ := by gcongr
      _ = C * (‖Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) q.1‖ * ‖h q.2‖) := by
          rw [one_mul, mul_one]
          change ‖stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2‖ * C * ‖h q.2‖ =
            C * (‖stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2‖ * ‖h q.2‖)
          ring
  have hslice_p : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f) p *
        star (Function.uncurry (stqqpftFun Λ₁ Λ₂ g h) p)).re =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        (star (kernelI Λ₁ (t 0) (p.2 0)) * stqqpftFun Λ₁ Λ₂ g f p.1 p.2 *
          star (kernelJ Λ₂ (t 1) (p.2 1)) * g (t - p.1) * star (h t)).re := by
    intro p
    dsimp only [Function.uncurry]
    rw [stqqpftFun_def Λ₁ Λ₂ g h p.1 p.2]
    let L : ℍ →L[ℝ] ℝ :=
      quatReCLM.comp
        ((ContinuousLinearMap.mul ℝ ℍ (stqqpftFun Λ₁ Λ₂ g f p.1 p.2)).comp quatStarCLM)
    have hcomm := L.integral_comp_comm
      (integrable_stqqpft_kernel' Λ₁ Λ₂ hg.isQuatWindowFun.memLp_two hh₂ p.1 p.2)
    change L (∫ t : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ (t 0) (p.2 0) * (h t * star (g (t - p.1))) * kernelJ Λ₂ (t 1) (p.2 1)) = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [L, quatStarCLM, quatReCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hstar_prod : star (h t * star (g (t - p.1))) = g (t - p.1) * star (h t) := by
      rw [star_mul, star_star]
    rw [star_mul, star_mul, hstar_prod]
    simp only [← mul_assoc]
    rw [re_mul_comm]
    simp only [mul_assoc]
  simp_rw [hslice_p]
  have hp_triple := integral_prod _ hint_triple
  have hswap_t := integral_prod_swap (μ := volume.prod volume) (ν := volume)
    (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦
      (star (kernelI Λ₁ (q.2 0) (q.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f q.1.1 q.1.2 *
        star (kernelJ Λ₂ (q.2 1) (q.1.2 1)) * g (q.2 - q.1.1) * star (h q.2)).re)
  have hp_swap_triple := integral_prod
    (fun z : EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
      (star (kernelI Λ₁ (z.swap.2 0) (z.swap.1.2 0)) * stqqpftFun Λ₁ Λ₂ g f z.swap.1.1 z.swap.1.2 *
        star (kernelJ Λ₂ (z.swap.2 1) (z.swap.1.2 1)) * g (z.swap.2 - z.swap.1.1) *
        star (h z.swap.2)).re)
    ((Measure.measurePreserving_swap.integrable_comp_emb
      (Homeomorph.prodComm _ _).measurableEmbedding).2 hint_triple)
  rw [← Measure.volume_eq_prod] at hp_triple
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hswap_t hp_swap_triple
  rw [← hp_triple, ← hswap_t, hp_swap_triple]
  dsimp only [Prod.swap]
  have hinv_mem : MemLp (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)) 2 volume :=
    memLp_stqqpftInvFun Λ₁ Λ₂ hg.isQuatWindowFun hS₁
  rw [realQuatInner_eq_integral_re hinv_mem hh₂, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only [stqqpftInvFun]
  rw [Quaternion.coe_mul_eq_smul, smul_mul_assoc, re_smul_quat]
  congr 1
  let L : ℍ →L[ℝ] ℝ :=
    quatReCLM.comp ((ContinuousLinearMap.mul ℝ ℍ).flip (star (h t)))
  have hcomm := L.integral_comp_comm
    (integrable_stqqpft_inversion_slice Λ₁ Λ₂ hg.isQuatWindowFun hS₁ t)
  dsimp only [L, quatReCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk] at hcomm
  rw [← Measure.volume_eq_prod] at hcomm
  exact hcomm

private lemma ae_eq_zero_of_forall_indicator_re_eq_zero
    {w : EuclideanSpace ℝ (Fin 2) → ℍ} (hw : MemLp w 2 volume)
    (h_ind : ∀ (s : Set (EuclideanSpace ℝ (Fin 2))) (q₀ : ℍ),
      MeasurableSet s → volume s < ∞ →
      ∫ t : EuclideanSpace ℝ (Fin 2), (w t * star (s.indicator (fun _ ↦ q₀) t)).re = 0) :
    w =ᵐ[volume] 0 := by
  have hcomp : ∀ q₀ : ℍ, (fun t : EuclideanSpace ℝ (Fin 2) ↦ (w t * star q₀).re) =ᵐ[volume] 0 := by
    intro q₀
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ (w t * star q₀).re
    have hφ_meas : AEStronglyMeasurable φ volume :=
      quatReCLM.continuous.comp_aestronglyMeasurable
        (((ContinuousLinearMap.mul ℝ ℍ).flip (star q₀)).continuous.comp_aestronglyMeasurable
          hw.aestronglyMeasurable)
    let ψ := hφ_meas.mk φ
    have hψ_meas : Measurable ψ := hφ_meas.stronglyMeasurable_mk.measurable
    have hφ_ψ : φ =ᵐ[volume] ψ := hφ_meas.ae_eq_mk
    have hind_eq : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), s.indicator φ =
        fun t : EuclideanSpace ℝ (Fin 2) ↦ (w t * star (s.indicator (fun _ ↦ q₀) t)).re := by
      intro s; funext t; by_cases ht : t ∈ s <;> simp [φ, ht]
    have hψ_on : ∀ (s : Set (EuclideanSpace ℝ (Fin 2))),
        MeasurableSet s → volume s < ∞ → IntegrableOn ψ s volume := by
      intro s hs_m hs_f
      have h_ind_w : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
          w t * star (s.indicator (fun _ ↦ q₀) t)) volume := by
        have h := integrable_mul_star_sub' hw
          (memLp_indicator_const 2 hs_m.nullMeasurableSet q₀ (Or.inr hs_f.ne)) 0
        simpa [sub_zero] using h
      have hφ_on : IntegrableOn φ s volume := by
        rw [← integrable_indicator_iff hs_m, hind_eq s]
        exact quatReCLM.integrable_comp h_ind_w
      exact hφ_on.congr (hφ_ψ.filter_mono ae_restrict_le)
    have hψ_int0 : ∀ (s : Set (EuclideanSpace ℝ (Fin 2))),
        MeasurableSet s → volume s < ∞ → ∫ t in s, ψ t = 0 := by
      intro s hs_m hs_f
      rw [setIntegral_congr_ae hs_m (hφ_ψ.mono fun t ht _ ↦ ht.symm), ← integral_indicator hs_m,
        hind_eq s]
      exact h_ind s q₀ hs_m hs_f
    have hψ_ball : ∀ n : ℕ, ∀ᵐ t ∂volume,
        t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1) → ψ t = 0 := by
      intro n
      let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1)
      let s_pos := B ∩ {t | 0 < ψ t}
      let s_neg := B ∩ {t | ψ t < 0}
      have hs_pos_m : MeasurableSet s_pos :=
        measurableSet_closedBall.inter (measurableSet_lt measurable_const hψ_meas)
      have hs_neg_m : MeasurableSet s_neg :=
        measurableSet_closedBall.inter (measurableSet_lt hψ_meas measurable_const)
      have hs_pos_f : volume s_pos < ∞ :=
        (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
      have hs_neg_f : volume s_neg < ∞ :=
        (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
      have h_ae_pos : ψ =ᵐ[volume.restrict s_pos] 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_mem hs_pos_m).mono fun _ ht ↦ le_of_lt ht.2)
          (hψ_on s_pos hs_pos_m hs_pos_f)).1 (hψ_int0 s_pos hs_pos_m hs_pos_f)
      have h_ae_neg : (fun t ↦ -ψ t) =ᵐ[volume.restrict s_neg] 0 := by
        have hneg_int : ∫ t in s_neg, (-ψ t) = 0 := by
          rw [integral_neg, hψ_int0 s_neg hs_neg_m hs_neg_f, neg_zero]
        exact (setIntegral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_mem hs_neg_m).mono fun _ ht ↦ neg_nonneg.2 (le_of_lt ht.2))
          (hψ_on s_neg hs_neg_m hs_neg_f).neg).1 hneg_int
      filter_upwards [(ae_restrict_iff' hs_pos_m).1 h_ae_pos,
        (ae_restrict_iff' hs_neg_m).1 h_ae_neg] with t ht_pos ht_neg htB
      refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        exact hgt.ne' (ht_pos ⟨htB, hgt⟩)
      · by_contra hlt
        push Not at hlt
        have h0 : -ψ t = 0 := ht_neg ⟨htB, hlt⟩
        linarith
    have hψ_zero : ψ =ᵐ[volume] 0 := by
      filter_upwards [ae_all_iff.2 hψ_ball] with t ht
      refine ht ⌈‖t‖⌉₊ (Metric.mem_closedBall.2 ?_)
      rw [dist_zero_right]
      exact (Nat.le_ceil ‖t‖).trans (le_add_of_nonneg_right zero_le_one)
    exact hφ_ψ.trans hψ_zero
  filter_upwards [hcomp 1, hcomp (-Quaternion.quatI), hcomp (-Quaternion.quatJ),
    hcomp (-Quaternion.quatK)] with t h1 hi hj hk
  dsimp only [Pi.zero_apply] at h1 hi hj hk ⊢
  ext <;> simp [Quaternion.quatI_def, Quaternion.quatJ_def, Quaternion.quatK_def]
    at h1 hi hj hk ⊢ <;> linarith

/-- **Almost-everywhere reconstruction formula for the STQQPFT** (Theorem 4.4):
for a nontrivial QWF `g` and `f ∈ L²(ℝ², ℍ)` with `stqqpftFun Λ₁ Λ₂ g f ∈ L¹(ℝ² × ℝ², ℍ)`,
`f =ᵐ[volume] stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)`. -/
theorem stqqpft_inversion_ae (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsNontrivialQuatWindowFun g)
    (hf : MemLp f 2 volume)
    (hS₁ : Integrable (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)) (volume.prod volume)) :
    f =ᵐ[volume] stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) := by
  have hinv_mem : MemLp (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)) 2 volume :=
    memLp_stqqpftInvFun Λ₁ Λ₂ hg.isQuatWindowFun hS₁
  have hdiff : f - stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_indicator_re_eq_zero (hf.sub hinv_mem) fun s q₀ hs_m hs_f ↦ ?_
    let h : EuclideanSpace ℝ (Fin 2) → ℍ := s.indicator (fun _ ↦ q₀)
    have hh₁ : Integrable h volume := (integrableOn_const hs_f.ne).integrable_indicator hs_m
    have hh₂ : MemLp h 2 volume :=
      memLp_indicator_const 2 hs_m.nullMeasurableSet q₀ (Or.inr hs_f.ne)
    have hweak := stqqpft_weak_inversion Λ₁ Λ₂ hB₁ hB₂ hg hf hS₁ hh₁ hh₂
    rw [realQuatInner_eq_integral_re hf hh₂, realQuatInner_eq_integral_re hinv_mem hh₂] at hweak
    have hint1 : Integrable (fun t ↦ (f t * star (h t)).re) volume := by
      have hm := integrable_mul_star_sub' hf hh₂ 0
      simpa only [sub_zero, quatReCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk] using quatReCLM.integrable_comp hm
    have hint2 : Integrable
        (fun t ↦ (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) t * star (h t)).re) volume := by
      have hm := integrable_mul_star_sub' hinv_mem hh₂ 0
      simpa only [sub_zero, quatReCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk] using quatReCLM.integrable_comp hm
    have hsub : (fun t : EuclideanSpace ℝ (Fin 2) ↦
          ((f - stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)) t * star (h t)).re) =
        fun t ↦ (f t * star (h t)).re -
          (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) t * star (h t)).re := by
      funext t; simp [sub_mul]
    rw [hsub, integral_sub hint1 hint2, hweak, sub_self]
  exact hdiff.mono fun t ht ↦ sub_eq_zero.1 ht

/-- **Pointwise reconstruction formula for continuous signals** (Theorem 4.4):
if in addition `f` and `stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)` are continuous, then
`f t = stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) t` for every `t ∈ ℝ²`. -/
theorem stqqpft_inversion_of_continuous (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsNontrivialQuatWindowFun g)
    (hf : MemLp f 2 volume)
    (hS₁ : Integrable (Function.uncurry (stqqpftFun Λ₁ Λ₂ g f)) (volume.prod volume))
    (hf_cont : Continuous f)
    (hinv_cont : Continuous (stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f)))
    (t : EuclideanSpace ℝ (Fin 2)) :
    f t = stqqpftInvFun Λ₁ Λ₂ g (stqqpftFun Λ₁ Λ₂ g f) t :=
  congrFun (hf_cont.ae_eq_iff_eq volume hinv_cont |>.1
    (stqqpft_inversion_ae Λ₁ Λ₂ hB₁ hB₂ hg hf hS₁)) t

end Papers.arxiv_2204_09017

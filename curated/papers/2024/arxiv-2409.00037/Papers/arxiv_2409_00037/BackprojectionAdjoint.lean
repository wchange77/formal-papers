module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel E. Hurtado, Axel Osses, Rodrigo
   Quezada, "Methods based on Radon transform for non-affine deformable image registration of
   noisy images", arXiv:2409.00037 (v1), https://arxiv.org/abs/2409.00037. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00037.DomainAndRadon

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Backprojection Operator, Adjoint Duality, and Normal Operators

This module formalizes the continuous linear backprojection (adjoint Radon) operator
$\mathcal{R}^\# : L^2(S^1_+ \times \mathbb{R}) \to L^2(\Omega)$, proves exact $L^2$ adjoint
duality $\langle \mathcal{R} f, g \rangle_{L^2(S^1_+ \times \mathbb{R})} =
\langle f, \mathcal{R}^\# g \rangle_{L^2(\Omega)}$, and constructs the self-adjoint positive
semidefinite normal operators $\mathcal{R}^\# \mathcal{R}$ and $(\mathcal{R}^\# \mathcal{R})^2$
on $L^2(\Omega)$ used in the $RSSD$ and $R^\# RSSD$ similarity measures.

## Main declarations

* `Papers.arxiv_2409_00037.domainBackprojL`, `Papers.arxiv_2409_00037.domainBackprojL_apply_ae`,
  `Papers.arxiv_2409_00037.norm_domainBackprojL_le`: bounded linear backprojection operator
  $\mathcal{R}^\# : L^2(S^1_+ \times \mathbb{R}) \toL[\mathbb{R}] L^2(\Omega)$.
* `Papers.arxiv_2409_00037.inner_domainRadonL_eq_inner_domainBackprojL`: exact $L^2$ adjoint
  duality between `domainRadonL` and `domainBackprojL`.
* `Papers.arxiv_2409_00037.radonNormalOp`, `Papers.arxiv_2409_00037.backprojNormalOp`:
  continuous linear operators $\mathcal{R}^\# \mathcal{R}$ and $(\mathcal{R}^\# \mathcal{R})^2$ on
  $L^2(\Omega)$, together with their symmetry, positivity, and operator-norm bounds.

## Source correspondence

From `arXiv:2409.00037v1` (`Article.tex`, Sections 3–4):
* Eq. `\eqref{eq:RadonTransform}`: `domainBackprojL`, `domainBackprojL_apply_ae`,
  `norm_domainBackprojL_le`, `inner_domainRadonL_eq_inner_domainBackprojL`.
* Eqs. `\eqref{eq:RadD}` & `\eqref{eq:RadD2}`: `radonNormalOp`, `backprojNormalOp`,
  `inner_radonNormalOp_eq_inner_domainRadonL`, `inner_backprojNormalOp_eq_inner_radonNormalOp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00037

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

section PlanarRadonBackproj

/-- Helper: `ENNReal.ofReal (|x| ^ 2) = ENNReal.ofReal |x| ^ (2 : ℝ)`. -/
private lemma ofReal_abs_sq_eq_rpow' (x : ℝ) :
    ENNReal.ofReal (|x| ^ 2) = ENNReal.ofReal |x| ^ (2 : ℝ) := by
  rw [sq, ENNReal.ofReal_mul (abs_nonneg x), ← sq, ENNReal.rpow_two]

/-- Helper: `ENNReal.ofReal (|g p| ^ 2)` has finite `lintegral` for any `g : Lp ℝ 2 μ`. -/
private lemma lintegral_ofReal_sq_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : Lp ℝ 2 μ) :
    (∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂μ) < ⊤ := by
  have h2 := (Lp.memLp g).eLpNorm_lt_top
  simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable g, ↓reduceIte, OfNat.ofNat_ne_zero,
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at h2
  rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h2
  refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) h2
  rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']

/-- `domainBackprojFun` equals `realDualRadonTransform` of the `upperSemicircle`-masked function. -/
private lemma domainBackprojFun_eq_realDualRadonTransform
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    domainBackprojFun g x =
      realDualRadonTransform
        (fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * g ω s) x := by
  rw [domainBackprojFun_apply, upperSemicircleMeasure_def,
    ← integral_indicator measurableSet_upperSemicircle, realDualRadonTransform_apply]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ upperSemicircle
  · simp [hω]
  · simp [hω]

/-- Helper: `sinogramMeasure` equals `radonMeasure2` restricted to `upperSemicircle ×ˢ Set.univ`. -/
private lemma sinogramMeasure_eq_restrict :
    sinogramMeasure = radonMeasure2.restrict (upperSemicircle ×ˢ Set.univ) := by
  rw [sinogramMeasure_def, upperSemicircleMeasure_def,
    radonMeasure2_def, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
    Measure.prod_restrict, Measure.restrict_univ]

/-- Helper: replacing a `sinogramMeasure` a.e.-equal function preserves `domainBackprojFun`. -/
private lemma ae_realDualRadonTransform_upperSemicircle_congr
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ}
    (hg : Function.uncurry g₁ =ᵐ[sinogramMeasure] Function.uncurry g₂) :
    domainBackprojFun g₁ =ᵐ[volume] domainBackprojFun g₂ := by
  have hae_u : ∀ᵐ p ∂radonMeasure2,
      p ∈ upperSemicircle ×ˢ (Set.univ : Set ℝ) → g₁ p.1 p.2 = g₂ p.1 p.2 := by
    rw [← ae_restrict_iff' (measurableSet_upperSemicircle.prod MeasurableSet.univ),
      ← sinogramMeasure_eq_restrict]
    exact hg
  have hae_r : Function.uncurry
      (fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * g₁ ω s) =ᵐ[radonMeasure2]
      Function.uncurry
        (fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * g₂ ω s) := by
    refine hae_u.mono fun p hp ↦ ?_
    change upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) p.1 * g₁ p.1 p.2 =
      upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) p.1 * g₂ p.1 p.2
    by_cases hmem : p.1 ∈ upperSemicircle
    · simp only [Set.indicator_of_mem hmem, one_mul, hp ⟨hmem, Set.mem_univ _⟩]
    · simp only [Set.indicator_of_notMem hmem, zero_mul]
  refine (ae_realDualRadonTransform_congr hae_r).mono fun x hx ↦ ?_
  rw [domainBackprojFun_eq_realDualRadonTransform, domainBackprojFun_eq_realDualRadonTransform]
  exact hx

/-- Slice $L^2$ bound for a measurable sinogram kernel along lines intersecting
$\Omega \subseteq \text{ball } 0\ R_0$. -/
private lemma lintegral_slice_backproj_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    {g₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ} (hg₁_m : Measurable g₁)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) ≤
      ENNReal.ofReal (2 * R₀) * ∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2) := by
  rw [← lintegral_indicator Ω.isOpen.measurableSet,
    ← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
      (planarFrameEquiv ω).measurableEmbedding
      (fun x ↦ (Ω : Set _).indicator (fun x ↦ ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) x)]
  have h_in : ∀ q : ℝ × ℝ, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ = q.1 := fun q ↦ by
    change ⟪q.1 • ω.1 + q.2 • perpUnit2 ω.1, ω.1⟫_ℝ = q.1
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
      inner_perpUnit2_left, mul_zero, add_zero]
  let indI : ℝ → ℝ≥0∞ := (Set.Ioo (-R₀) R₀).indicator 1
  have hdom : ∀ q : ℝ × ℝ,
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (fun x ↦ ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) (planarFrameEquiv ω q) ≤
      indI q.2 * ENNReal.ofReal (|g₁ (ω, q.1)| ^ 2) := fun q ↦ by
    by_cases hmem : planarFrameEquiv ω q ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · have hq2 := (abs_lt_of_planarFrameEquiv_mem_ball hΩ ω hmem).2
      simp [indI, Set.indicator_of_mem hmem, h_in,
        Set.indicator_of_mem (Set.mem_Ioo.mpr (abs_lt.mp hq2))]
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hdom_m : Measurable (fun q : ℝ × ℝ ↦
      indI q.2 * ENNReal.ofReal (|g₁ (ω, q.1)| ^ 2)) :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd).mul
      (((hg₁_m.comp (measurable_const.prodMk measurable_fst)).norm.pow_const 2).ennreal_ofReal)
  calc (∫⁻ q : ℝ × ℝ, (Ω : Set _).indicator
          (fun x ↦ ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) (planarFrameEquiv ω q))
      ≤ ∫⁻ q : ℝ × ℝ, indI q.2 * ENNReal.ofReal (|g₁ (ω, q.1)| ^ 2) := lintegral_mono hdom
    _ = ∫⁻ s : ℝ, (∫⁻ t : ℝ, indI t * ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) :=
        lintegral_prod _ hdom_m.aemeasurable
    _ = ∫⁻ s : ℝ, (∫⁻ t : ℝ, indI t) * ENNReal.ofReal (|g₁ (ω, s)| ^ 2) :=
        lintegral_congr fun s ↦ lintegral_mul_const _ (measurable_const.indicator measurableSet_Ioo)
    _ = ENNReal.ofReal (2 * R₀) * ∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2) := by
        have hvol : (∫⁻ t : ℝ, indI t) = ENNReal.ofReal (2 * R₀) := by
          dsimp only [indI]
          rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
          congr 1
          ring
        simp_rw [hvol]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Squared `lintegral` bound for `domainBackprojFun` on $\Omega \subseteq \text{ball } 0\ R_0$. -/
private lemma lintegral_sq_domainBackprojFun_le {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (g : Lp ℝ 2 sinogramMeasure) :
    (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (|domainBackprojFun (Function.curry g) x| ^ 2)) ≤
      ENNReal.ofReal (4 * Real.pi * R₀) *
        (∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure) := by
  have hg_ae : AEStronglyMeasurable (Function.uncurry (Function.curry g)) sinogramMeasure := by
    simpa using Lp.aestronglyMeasurable g
  let g₁ := hg_ae.mk (Function.uncurry (Function.curry g))
  have hg₁_m : Measurable g₁ := hg_ae.stronglyMeasurable_mk.measurable
  have hconj : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hae_bp : domainBackprojFun (Function.curry g) =ᵐ[volume]
      domainBackprojFun (Function.curry g₁) :=
    ae_realDualRadonTransform_upperSemicircle_congr hg_ae.ae_eq_mk
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (|domainBackprojFun (Function.curry g₁) x| ^ 2) ≤
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure := by
    intro x
    have hmap_m : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)|) :=
      (hg₁_m.comp (measurable_id.prodMk (Continuous.measurable (by fun_prop)))).norm.ennreal_ofReal
    have habs : ENNReal.ofReal |domainBackprojFun (Function.curry g₁) x| ≤
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (1 : ℝ≥0∞) * ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ∂upperSemicircleMeasure := by
      rw [domainBackprojFun_apply, ← Real.eNorm_eq_ofReal_abs]
      calc ‖∫ ω, g₁ (ω, ⟪x, ω.1⟫_ℝ) ∂upperSemicircleMeasure‖ₑ
          ≤ ∫⁻ ω, ‖g₁ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ∂upperSemicircleMeasure :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ ω, (1 : ℝ≥0∞) * ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ∂upperSemicircleMeasure := by
            refine lintegral_congr fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, one_mul]
    have h1_ae : AEMeasurable
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ≥0∞))
        upperSemicircleMeasure := aemeasurable_const
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq upperSemicircleMeasure hconj
      h1_ae hmap_m.aemeasurable
    have h1_sq : (∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 : ℝ≥0∞) ^ (2 : ℝ) ∂upperSemicircleMeasure) ≤ ENNReal.ofReal (2 * Real.pi) := by
      simpa using upperSemicircleMeasure_univ_le
    have hsq2 : (∫⁻ ω, ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ (2 : ℝ) ∂upperSemicircleMeasure) =
        ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure := by
      refine lintegral_congr fun ω ↦ ?_
      exact (ofReal_abs_sq_eq_rpow' _).symm
    rw [ofReal_abs_sq_eq_rpow']
    calc (ENNReal.ofReal |domainBackprojFun (Function.curry g₁) x|) ^ (2 : ℝ)
        ≤ (∫⁻ ω, (1 : ℝ≥0∞) * ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ∂upperSemicircleMeasure) ^
            (2 : ℝ) := ENNReal.rpow_le_rpow habs (by norm_num)
      _ ≤ ((∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (1 : ℝ≥0∞) ^ (2 : ℝ) ∂upperSemicircleMeasure) ^ (1 / 2 : ℝ) *
            (∫⁻ ω, ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ (2 : ℝ) ∂upperSemicircleMeasure) ^
              (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hhold (by norm_num)
      _ = (∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (1 : ℝ≥0∞) ^ (2 : ℝ) ∂upperSemicircleMeasure) *
            ∫⁻ ω, ENNReal.ofReal |g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ (2 : ℝ) ∂upperSemicircleMeasure := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
      _ ≤ ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure := by
          rw [hsq2]
          exact mul_le_mul_left h1_sq _
  have hjoint_m : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ENNReal.ofReal (|g₁ (q.2, ⟪q.1, q.2.1⟫_ℝ)| ^ 2)) :=
    ((hg₁_m.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))).norm.pow_const
      2).ennreal_ofReal
  have h_prod_g1 : (∫⁻ ω, (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure) =
      ∫⁻ p, ENNReal.ofReal (|g₁ p| ^ 2) ∂sinogramMeasure :=
    (lintegral_prod _ (hg₁_m.norm.pow_const 2).ennreal_ofReal.aemeasurable).symm
  calc (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (|domainBackprojFun (Function.curry g) x| ^ 2))
      = ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (|domainBackprojFun (Function.curry g₁) x| ^ 2) :=
        lintegral_congr_ae (ae_restrict_of_ae (hae_bp.mono fun x hx ↦ by
          dsimp only
          rw [hx]))
    _ ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure :=
        setLIntegral_mono' Ω.isOpen.measurableSet fun x _ ↦ hpt x
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ω, (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) ∂upperSemicircleMeasure := by
        congr 1
        exact lintegral_lintegral_swap hjoint_m.aemeasurable
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ω, ENNReal.ofReal (2 * R₀) *
            (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure :=
        mul_le_mul_right (lintegral_mono (lintegral_slice_backproj_le hΩ hg₁_m)) _
    _ = ENNReal.ofReal (4 * Real.pi * R₀) *
          ∫⁻ ω, (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul Real.two_pi_pos.le]
        congr 2
        ring
    _ = ENNReal.ofReal (4 * Real.pi * R₀) *
          ∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure := by
        rw [h_prod_g1]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hg_ae.ae_eq_mk] with p hp
        have hp' : g p = g₁ p := hp
        rw [hp']

/-- `domainBackprojFun (Function.curry g)` belongs to $L^2(\Omega)$ whenever
$g \in L^2(S^1_+ \times \mathbb{R})$ and $\Omega \subseteq \text{ball } 0\ R_0$. -/
theorem memLp_domainBackprojFun {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (g : Lp ℝ 2 sinogramMeasure) :
    MemLp (domainBackprojFun (Function.curry g)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hg_ae : AEStronglyMeasurable (Function.uncurry (Function.curry g)) sinogramMeasure := by
    simpa using Lp.aestronglyMeasurable g
  have hrad_ae : AEStronglyMeasurable
      (Function.uncurry
        (fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * Function.curry g ω s))
      radonMeasure2 := by
    let g₁ := hg_ae.mk (Function.uncurry (Function.curry g))
    have h_m : AEStronglyMeasurable
        (Function.uncurry
          (fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * g₁ (ω, s)))
        radonMeasure2 :=
      (((measurable_const.indicator measurableSet_upperSemicircle).comp measurable_fst).mul
        hg_ae.stronglyMeasurable_mk.measurable).aestronglyMeasurable
    refine h_m.congr ?_
    have hae_u : ∀ᵐ p ∂radonMeasure2,
        p ∈ upperSemicircle ×ˢ (Set.univ : Set ℝ) → Function.curry g p.1 p.2 = g₁ (p.1, p.2) := by
      rw [← ae_restrict_iff' (measurableSet_upperSemicircle.prod MeasurableSet.univ),
        ← sinogramMeasure_eq_restrict]
      exact hg_ae.ae_eq_mk
    refine hae_u.mono fun p hp ↦ ?_
    change upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) p.1 * g₁ (p.1, p.2) =
      upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) p.1 * Function.curry g p.1 p.2
    by_cases hmem : p.1 ∈ upperSemicircle
    · simp only [Set.indicator_of_mem hmem, one_mul, hp ⟨hmem, Set.mem_univ _⟩]
    · simp only [Set.indicator_of_notMem hmem, zero_mul]
  have hbp_ae : AEStronglyMeasurable (domainBackprojFun (Function.curry g))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ((aestronglyMeasurable_realDualRadonTransform hrad_ae).mono_measure
      Measure.restrict_le_self).congr (.of_forall fun x ↦ ?_)
    exact (domainBackprojFun_eq_realDualRadonTransform _ x).symm
  simp only [MemLp, eLpNorm, eLpNorm', hbp_ae, ↓reduceIte, OfNat.ofNat_ne_zero,
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  have hfin : (∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure) < ⊤ :=
    lintegral_ofReal_sq_lt_top sinogramMeasure g
  have hle := lintegral_sq_domainBackprojFun_le hΩ g
  have hlt2 : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ENNReal.ofReal (|domainBackprojFun (Function.curry g) x| ^ 2)) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hcon : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖domainBackprojFun (Function.curry g) x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (|domainBackprojFun (Function.curry g) x| ^ 2) := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']
  rw [hcon]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt2.ne

/-- $L^2$ norm bound for
`(memLp_domainBackprojFun hΩ g).toLp (domainBackprojFun (Function.curry g))`. -/
theorem norm_toLp_domainBackprojFun_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (g : Lp ℝ 2 sinogramMeasure) :
    ‖(memLp_domainBackprojFun hΩ g).toLp (domainBackprojFun (Function.curry g))‖ ≤
      Real.sqrt (4 * Real.pi * R₀) * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Lp.norm_def, Lp.norm_def]
  simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable _, ↓reduceIte, OfNat.ofNat_ne_zero,
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have h1 : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(memLp_domainBackprojFun hΩ g).toLp (domainBackprojFun (Function.curry g)) x‖ₑ ^
        (2 : ℝ)) =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (|domainBackprojFun (Function.curry g) x| ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_domainBackprojFun hΩ g).coeFn_toLp] with x hx
    rw [hx, Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']
  have h2 : (∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂sinogramMeasure) =
      ∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure := by
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']
  have hle := lintegral_sq_domainBackprojFun_le hΩ g
  rw [← h1, ← h2] at hle
  have hfin_rhs : (∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂sinogramMeasure) ≠ ⊤ := by
    have h2' := (Lp.memLp g).eLpNorm_lt_top
    simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable g, ↓reduceIte, OfNat.ofNat_ne_zero,
      ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at h2'
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h2'
    exact h2'.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_rhs) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  simpa only [ENNReal.rpow_two] using htoReal

private lemma ae_integrable_slice_backproj {R₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (g : Lp ℝ 2 sinogramMeasure) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Function.curry g ω ⟪x, ω.1⟫_ℝ) upperSemicircleMeasure := by
  have hg_ae : AEStronglyMeasurable (Function.uncurry (Function.curry g)) sinogramMeasure := by
    simpa using Lp.aestronglyMeasurable g
  let g₁ := hg_ae.mk (Function.uncurry (Function.curry g))
  have hg₁_m : Measurable g₁ := hg_ae.stronglyMeasurable_mk.measurable
  have hjoint_m : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ENNReal.ofReal (|g₁ (q.2, ⟪q.1, q.2.1⟫_ℝ)| ^ 2)) :=
    ((hg₁_m.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))).norm.pow_const
      2).ennreal_ofReal
  have h_prod_g1 : (∫⁻ ω, (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure) =
      ∫⁻ p, ENNReal.ofReal (|g₁ p| ^ 2) ∂sinogramMeasure :=
    (lintegral_prod _ (hg₁_m.norm.pow_const 2).ennreal_ofReal.aemeasurable).symm
  have hton : (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure) < ⊤ := by
    rw [lintegral_lintegral_swap hjoint_m.aemeasurable]
    have hfin : (∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure) < ⊤ :=
      lintegral_ofReal_sq_lt_top sinogramMeasure g
    calc (∫⁻ ω, (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) ∂upperSemicircleMeasure)
        ≤ ∫⁻ ω, ENNReal.ofReal (2 * R₀) *
            (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure :=
          lintegral_mono (lintegral_slice_backproj_le hΩ hg₁_m)
      _ = ENNReal.ofReal (2 * R₀) *
            ∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h_prod_g1]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hg_ae.ae_eq_mk] with p hp
          have hp' : g p = g₁ p := hp
          rw [hp']
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hae_x1 : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g₁ (ω, ⟪x, ω.1⟫_ℝ)) upperSemicircleMeasure := by
    refine (ae_lt_top' (hjoint_m.lintegral_prod_right').aemeasurable hton.ne).mono fun x hx ↦ ?_
    have hm_x : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g₁ (ω, ⟪x, ω.1⟫_ℝ)) :=
      hg₁_m.comp (measurable_id.prodMk (Continuous.measurable (by fun_prop)))
    have hmem2 : MemLp (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g₁ (ω, ⟪x, ω.1⟫_ℝ)) 2 upperSemicircleMeasure := by
      simp only [MemLp, eLpNorm, eLpNorm', hm_x.aestronglyMeasurable, ↓reduceIte,
        OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
      have hcon : (∫⁻ ω, ‖g₁ (ω, ⟪x, ω.1⟫_ℝ)‖ₑ ^ (2 : ℝ) ∂upperSemicircleMeasure) =
          ∫⁻ ω, ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2) ∂upperSemicircleMeasure := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']
      rw [hcon]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne
    exact hmem2.integrable one_le_two
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg_ae.ae_eq_mk
  let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_ind_m : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        indN (q.2, ⟪q.1, q.2.1⟫_ℝ)) :=
    hindN.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
  have hN_slices : ∀ᵐ ω ∂upperSemicircleMeasure, ∫⁻ s : ℝ, indN (ω, s) = 0 :=
    (lintegral_eq_zero_iff hindN.lintegral_prod_right').mp <| by
      rw [← lintegral_prod _ hindN.aemeasurable, ← sinogramMeasure_def,
        lintegral_indicator_one hN_meas, hN_zero]
  have hzero_N : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∫⁻ ω, indN (ω, ⟪x, ω.1⟫_ℝ) ∂upperSemicircleMeasure = 0 := by
    rw [lintegral_lintegral_swap h_ind_m.aemeasurable]
    refine (lintegral_eq_zero_iff (h_ind_m.comp measurable_swap).lintegral_prod_right').mpr
      (hN_slices.mono fun ω hω ↦ ?_)
    change ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), indN (ω, ⟪x, ω.1⟫_ℝ) = 0
    refine le_antisymm ?_ bot_le
    calc (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), indN (ω, ⟪x, ω.1⟫_ℝ))
        ≤ ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ q : ℝ × ℝ, indN (ω, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ) ∂(volume.prod volume) := by
          rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
            (planarFrameEquiv ω).measurableEmbedding (fun x ↦ indN (ω, ⟪x, ω.1⟫_ℝ))]
      _ = ∫⁻ q : ℝ × ℝ, indN (ω, q.1) ∂(volume.prod volume) := by
          refine lintegral_congr fun q ↦ ?_
          have h_in : ⟪planarFrameEquiv ω q, ω.1⟫_ℝ = q.1 := by
            change ⟪q.1 • ω.1 + q.2 • perpUnit2 ω.1, ω.1⟫_ℝ = q.1
            rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
              mul_one, inner_perpUnit2_left, mul_zero, add_zero]
          rw [h_in]
      _ = 0 := by
          have h_pm : Measurable (fun a : ℝ × ℝ ↦ indN (ω, a.1)) :=
            hindN.comp (measurable_const.prodMk measurable_fst)
          rw [lintegral_prod _ h_pm.aemeasurable]
          exact (lintegral_eq_zero_iff h_pm.lintegral_prod_right').mpr
            (((lintegral_eq_zero_iff (hindN.comp (measurable_const.prodMk measurable_id))).mp hω
              ).mono fun s hs ↦ by simpa using hs)
  have hae_x2 : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Function.curry g ω ⟪x, ω.1⟫_ℝ) =ᵐ[upperSemicircleMeasure]
        fun ω ↦ g₁ (ω, ⟪x, ω.1⟫_ℝ) := by
    refine ((lintegral_eq_zero_iff h_ind_m.lintegral_prod_right').mp hzero_N).mono fun x hx ↦ ?_
    have h0 := (lintegral_eq_zero_iff (hindN.comp
      (measurable_id.prodMk (Continuous.measurable (by fun_prop))))).mp hx
    exact h0.mono fun ω hω ↦ by_contra fun hne ↦ by
      have hne' : (ω, ⟪x, ω.1⟫_ℝ) ∈ {p | Function.uncurry (Function.curry g) p = g₁ p}ᶜ := hne
      simp [indN, Set.indicator_of_mem (hN_sub hne')] at hω
  filter_upwards [hae_x1, hae_x2] with x hx1 hx2
  exact hx1.congr hx2.symm

/-- The continuous linear backprojection (adjoint Radon) operator
$\mathcal{R}^\# : L^2(S^1_+ \times \mathbb{R}) \to L^2(\Omega)$ on a bounded domain
$\Omega \subseteq \text{ball } 0\ R_0$. -/
noncomputable def domainBackprojL {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    Lp ℝ 2 sinogramMeasure →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_domainBackprojFun hΩ g).toLp (domainBackprojFun (Function.curry g))
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have hg_add : Function.uncurry (Function.curry (g₁ + g₂ : Lp ℝ 2 _)) =ᵐ[
            sinogramMeasure]
            Function.uncurry (fun ω s ↦ Function.curry g₁ ω s + Function.curry g₂ ω s) := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with p hp
          exact hp
        have hbp12 := ae_mono
          (Measure.restrict_le_self (s := (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
          (ae_realDualRadonTransform_upperSemicircle_congr hg_add)
        filter_upwards [(memLp_domainBackprojFun hΩ (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_domainBackprojFun hΩ g₁).toLp _)
            ((memLp_domainBackprojFun hΩ g₂).toLp _),
          (memLp_domainBackprojFun hΩ g₁).coeFn_toLp,
          (memLp_domainBackprojFun hΩ g₂).coeFn_toLp,
          hbp12,
          ae_integrable_slice_backproj hΩ g₁,
          ae_integrable_slice_backproj hΩ g₂] with x hx12 hadd hx1 hx2 hbp hi1 hi2
        rw [hx12, hadd, Pi.add_apply, hx1, hx2, hbp, domainBackprojFun_apply,
          domainBackprojFun_apply, domainBackprojFun_apply]
        exact integral_add hi1 hi2
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have hg_smul : Function.uncurry (Function.curry (c • g : Lp ℝ 2 _)) =ᵐ[
            sinogramMeasure]
            Function.uncurry (fun ω s ↦ c * Function.curry g ω s) := by
          filter_upwards [Lp.coeFn_smul c g] with p hp
          exact hp
        have hbpc := ae_mono
          (Measure.restrict_le_self (s := (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
          (ae_realDualRadonTransform_upperSemicircle_congr hg_smul)
        filter_upwards [(memLp_domainBackprojFun hΩ (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_domainBackprojFun hΩ g).toLp _),
          (memLp_domainBackprojFun hΩ g).coeFn_toLp, hbpc] with x hxc hsmul hx hbc
        dsimp only [RingHom.id_apply]
        rw [hxc, hsmul, Pi.smul_apply, hx, hbc, domainBackprojFun_apply,
          domainBackprojFun_apply, smul_eq_mul]
        exact integral_const_mul c _ }
    (Real.sqrt (4 * Real.pi * R₀)) (norm_toLp_domainBackprojFun_le hR₀ hΩ)

/-- Almost-everywhere evaluation of `domainBackprojL`. -/
theorem domainBackprojL_apply_ae {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (g : Lp ℝ 2 sinogramMeasure) :
    (domainBackprojL hR₀ hΩ g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      domainBackprojFun (Function.curry g) :=
  (memLp_domainBackprojFun hΩ g).coeFn_toLp

/-- Operator norm bound $\|\mathcal{R}^\#\| \le \sqrt{4\pi R_0}$ for `domainBackprojL`. -/
theorem norm_domainBackprojL_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    ‖domainBackprojL hR₀ hΩ‖ ≤ Real.sqrt (4 * Real.pi * R₀) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Exact $L^2$ adjoint duality between `domainRadonL` and `domainBackprojL`:
$\langle \mathcal{R} f, g \rangle_{L^2(S^1_+ \times \mathbb{R})} =
  \langle f, \mathcal{R}^\# g \rangle_{L^2(\Omega)}$. -/
theorem inner_domainRadonL_eq_inner_domainBackprojL {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (g : Lp ℝ 2 sinogramMeasure) :
    ⟪domainRadonL hR₀ hΩ f, g⟫_ℝ = ⟪f, domainBackprojL hR₀ hΩ g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h_lhs : (∫ p, inner ℝ ((domainRadonL hR₀ hΩ f) p) (g p) ∂sinogramMeasure) =
      ∫ ω, (∫ s : ℝ, domainRadonFun Ω f ω s * Function.curry g ω s) ∂upperSemicircleMeasure := by
    have hcon : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        inner ℝ ((domainRadonL hR₀ hΩ f) p) (g p)) =ᵐ[sinogramMeasure]
        fun p ↦ domainRadonFun Ω f p.1 p.2 * g p := by
      filter_upwards [domainRadonL_apply_ae hR₀ hΩ f] with p hp
      rw [hp, real_inner_eq_re_inner, RCLike.re_to_real, mul_comm]
      rfl
    have hcon' : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        (domainRadonL hR₀ hΩ f) p * g p) =ᵐ[sinogramMeasure]
        fun p ↦ domainRadonFun Ω f p.1 p.2 * Function.curry g p.1 p.2 := by
      filter_upwards [domainRadonL_apply_ae hR₀ hΩ f] with p hp
      rw [hp]
      rfl
    have hprod := integral_prod (fun p ↦ domainRadonFun Ω f p.1 p.2 * Function.curry g p.1 p.2)
      (((Lp.memLp (domainRadonL hR₀ hΩ f)).integrable_mul (Lp.memLp g)).congr hcon')
    rw [← sinogramMeasure_def] at hprod
    exact (integral_congr_ae hcon).trans hprod
  have h_rhs : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      inner ℝ (f x) ((domainBackprojL hR₀ hΩ g) x)) =
      ∫ x, zeroExtendDomain Ω f x * domainBackprojFun (Function.curry g) x := by
    have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        inner ℝ (f x) ((domainBackprojL hR₀ hΩ g) x)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ f x * domainBackprojFun (Function.curry g) x := by
      filter_upwards [domainBackprojL_apply_ae hR₀ hΩ g] with x hx
      rw [hx, RCLike.inner_apply]
      simp [mul_comm]
    rw [integral_congr_ae hcon, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · simp [zeroExtendDomain_def, Set.indicator_of_mem hx]
    · simp [zeroExtendDomain_def, Set.indicator_of_notMem hx]
  rw [h_lhs, h_rhs]
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
    fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * Function.curry g ω s
  have h_dual_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      domainBackprojFun (Function.curry g) x = realDualRadonTransform G x :=
    domainBackprojFun_eq_realDualRadonTransform (Function.curry g)
  simp_rw [h_dual_eq]
  have h_prod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        zeroExtendDomain Ω f p.1 * G p.2 ⟪p.1, p.2.1⟫_ℝ)
      (volume.prod (Measure.toSphere volume)) := by
    have hf₀_ae : AEStronglyMeasurable (zeroExtendDomain Ω f) volume :=
      aestronglyMeasurable_zeroExtendDomain Ω f
    have hg_ae : AEStronglyMeasurable (Function.uncurry (Function.curry g)) sinogramMeasure := by
      simpa using Lp.aestronglyMeasurable g
    let g₁ := hg_ae.mk (Function.uncurry (Function.curry g))
    have hg₁_m : Measurable g₁ := hg_ae.stronglyMeasurable_mk.measurable
    let G₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → ℝ :=
      fun ω s ↦ upperSemicircle.indicator (fun _ ↦ (1 : ℝ)) ω * g₁ (ω, s)
    have hG₁_m : Measurable (Function.uncurry G₁) :=
      ((measurable_const.indicator measurableSet_upperSemicircle).comp measurable_fst).mul hg₁_m
    have h_ae_prod : (fun p : EuclideanSpace ℝ (Fin 2) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        zeroExtendDomain Ω f p.1 * G p.2 ⟪p.1, p.2.1⟫_ℝ) =ᵐ[
        volume.prod (Measure.toSphere volume)]
        fun p ↦ zeroExtendDomain Ω f p.1 *
          ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            G₁ p.2 ⟪p.1, p.2.1⟫_ℝ) := by
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hg_ae.ae_eq_mk
      let N' := upperSemicircle ×ˢ (Set.univ : Set ℝ) ∩ N
      have hN'_meas : MeasurableSet N' :=
        (measurableSet_upperSemicircle.prod MeasurableSet.univ).inter hN_meas
      let indN : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := N'.indicator 1
      have hindN : Measurable indN := measurable_const.indicator hN'_meas
      have hm_prod : Measurable
          (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            indN (p.2, ⟪p.1, p.2.1⟫_ℝ)) :=
        hindN.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop)))
      have hN_slices : ∀ᵐ ω ∂upperSemicircleMeasure, ∫⁻ s : ℝ, indN (ω, s) = 0 :=
        (lintegral_eq_zero_iff hindN.lintegral_prod_right').mp <| by
          rw [← lintegral_prod _ hindN.aemeasurable, ← sinogramMeasure_def,
            lintegral_indicator_one hN'_meas]
          exact measure_mono_null Set.inter_subset_right hN_zero
      have hzero :
          ∫⁻ p, indN (p.2, ⟪p.1, p.2.1⟫_ℝ) ∂(volume.prod (Measure.toSphere volume)) = 0 := by
        rw [lintegral_prod_symm _ hm_prod.aemeasurable]
        refine (lintegral_eq_zero_iff (hm_prod.comp measurable_swap).lintegral_prod_right').mpr ?_
        rw [upperSemicircleMeasure_def, ae_restrict_iff' measurableSet_upperSemicircle] at hN_slices
        refine hN_slices.mono fun ω hω ↦ ?_
        by_cases hmem : ω ∈ upperSemicircle
        · have hω' := hω hmem
          change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0
          rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
            (planarFrameEquiv ω).measurableEmbedding (fun x ↦ indN (ω, ⟪x, ω.1⟫_ℝ))]
          have h_pm : Measurable (fun a : ℝ × ℝ ↦ indN (ω, a.1)) :=
            hindN.comp (measurable_const.prodMk measurable_fst)
          have h_in : ∀ q : ℝ × ℝ, indN (ω, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ) = indN (ω, q.1) :=
            fun q ↦ by
              congr 2
              change ⟪q.1 • ω.1 + q.2 • perpUnit2 ω.1, ω.1⟫_ℝ = q.1
              rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
                RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
                mul_one, inner_perpUnit2_left, mul_zero, add_zero]
          simp_rw [h_in]
          rw [lintegral_prod _ h_pm.aemeasurable]
          exact (lintegral_eq_zero_iff h_pm.lintegral_prod_right').mpr
            (((lintegral_eq_zero_iff (hindN.comp (measurable_const.prodMk measurable_id))).mp hω'
              ).mono fun s hs ↦ by simpa using hs)
        · change ∫⁻ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0
          have hall0 : ∀ x : EuclideanSpace ℝ (Fin 2), indN (ω, ⟪x, ω.1⟫_ℝ) = 0 := fun x ↦ by
            simp [indN, N', hmem]
          simp_rw [hall0]
          exact lintegral_zero
      refine ((lintegral_eq_zero_iff hm_prod).mp hzero).mono fun p hp ↦ ?_
      dsimp only
      by_cases hxΩ : p.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · rw [Set.indicator_of_mem hxΩ, one_mul]
        by_cases hmem : p.2 ∈ upperSemicircle
        · have hnotN : (p.2, ⟪p.1, p.2.1⟫_ℝ) ∉ N := by
            intro hN
            have : (p.2, ⟪p.1, p.2.1⟫_ℝ) ∈ N' := ⟨⟨hmem, Set.mem_univ _⟩, hN⟩
            simp [indN, Set.indicator_of_mem this] at hp
          have heq : Function.curry g p.2 ⟪p.1, p.2.1⟫_ℝ = g₁ (p.2, ⟪p.1, p.2.1⟫_ℝ) :=
            by_contra fun hne ↦ hnotN (hN_sub hne)
          simp only [G, G₁, Set.indicator_of_mem hmem, one_mul]
          exact congrArg _ heq
        · simp [G, G₁, Set.indicator_of_notMem hmem]
      · simp [zeroExtendDomain_def, Set.indicator_of_notMem hxΩ]
    refine Integrable.congr ?_ h_ae_prod.symm
    have h_fL2 : MemLp
        (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          zeroExtendDomain Ω f p.1) 2 (volume.prod (Measure.toSphere volume)) := by
      have hf_fst : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            zeroExtendDomain Ω f p.1) (volume.prod (Measure.toSphere volume)) :=
        hf₀_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      simp only [MemLp, eLpNorm, eLpNorm', hf_fst, ↓reduceIte, OfNat.ofNat_ne_zero,
        ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
      rw [lintegral_prod _ (hf_fst.eNorm.pow_const 2)]
      have hconst : ∀ x : EuclideanSpace ℝ (Fin 2),
          (∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖zeroExtendDomain Ω f x‖ₑ ^ (2 : ℝ) ∂Measure.toSphere volume) =
          ENNReal.ofReal (2 * Real.pi) * ‖zeroExtendDomain Ω f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
        rw [lintegral_const, toSphere_volume_two_univ, mul_comm]
      simp_rw [hconst]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hcon : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          ‖zeroExtendDomain Ω f x‖ₑ ^ (2 : ℝ)) =
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_indicator Ω.isOpen.measurableSet]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        · simp [zeroExtendDomain_def, Set.indicator_of_mem hx]
        · simp [zeroExtendDomain_def, Set.indicator_of_notMem hx]
      rw [hcon]
      have h2 := (Lp.memLp f).eLpNorm_lt_top
      simp only [eLpNorm, eLpNorm', Lp.aestronglyMeasurable f, ↓reduceIte, OfNat.ofNat_ne_zero,
        ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat] at h2
      rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at h2
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2).ne
    have h_G1L2 : MemLp
        (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            G₁ p.2 ⟪p.1, p.2.1⟫_ℝ) 2 (volume.prod (Measure.toSphere volume)) := by
      have hm_G : Measurable
          (fun p : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) p.1 *
              G₁ p.2 ⟪p.1, p.2.1⟫_ℝ) :=
        ((measurable_const.indicator Ω.isOpen.measurableSet).comp measurable_fst).mul
          (hG₁_m.comp (measurable_snd.prodMk (Continuous.measurable (by fun_prop))))
      simp only [MemLp, eLpNorm, eLpNorm', hm_G.aestronglyMeasurable, ↓reduceIte,
        OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
      rw [lintegral_prod_symm _ (hm_G.eNorm.pow_const 2).aemeasurable]
      have h_omega : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ x : EuclideanSpace ℝ (Fin 2),
            ‖(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) x *
              G₁ ω ⟪x, ω.1⟫_ℝ‖ₑ ^ (2 : ℝ)) ≤
          upperSemicircle.indicator (fun _ ↦ ENNReal.ofReal (2 * R₀)) ω *
            ∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2) := by
        intro ω
        by_cases hmem : ω ∈ upperSemicircle
        · rw [Set.indicator_of_mem hmem]
          have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦
              ‖(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) x *
                G₁ ω ⟪x, ω.1⟫_ℝ‖ₑ ^ (2 : ℝ)) =
              (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator
                (fun x ↦ ENNReal.ofReal (|g₁ (ω, ⟪x, ω.1⟫_ℝ)| ^ 2)) := by
            ext x
            by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
            · simp only [G₁, Set.indicator_of_mem hx, Set.indicator_of_mem hmem, one_mul,
                Real.eNorm_eq_ofReal_abs, ofReal_abs_sq_eq_rpow']
            · simp [Set.indicator_of_notMem hx]
          rw [hcon, lintegral_indicator Ω.isOpen.measurableSet]
          exact lintegral_slice_backproj_le hΩ hg₁_m ω
        · have hall0 : ∀ x : EuclideanSpace ℝ (Fin 2),
              ‖(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) x *
                G₁ ω ⟪x, ω.1⟫_ℝ‖ₑ ^ (2 : ℝ) = 0 := fun x ↦ by
            simp [G₁, Set.indicator_of_notMem hmem]
          simp_rw [hall0]
          simp
      have h_prod_g1 :
          (∫⁻ ω, (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure) =
            ∫⁻ p, ENNReal.ofReal (|g₁ p| ^ 2) ∂sinogramMeasure :=
        (lintegral_prod _ (hg₁_m.norm.pow_const 2).ennreal_ofReal.aemeasurable).symm
      have hfin : (∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure) < ⊤ :=
        lintegral_ofReal_sq_lt_top sinogramMeasure g
      have htot : (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ x : EuclideanSpace ℝ (Fin 2),
            ‖(Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ)) x *
              G₁ ω ⟪x, ω.1⟫_ℝ‖ₑ ^ (2 : ℝ)) ∂Measure.toSphere volume) < ⊤ := by
        calc (∫⁻ ω, (∫⁻ x, ‖(Ω : Set _).indicator (fun _ ↦ (1 : ℝ)) x *
                G₁ ω ⟪x, ω.1⟫_ℝ‖ₑ ^ (2 : ℝ)) ∂Measure.toSphere volume)
            ≤ ∫⁻ ω, upperSemicircle.indicator (fun _ ↦ ENNReal.ofReal (2 * R₀)) ω *
                (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂Measure.toSphere volume :=
              lintegral_mono h_omega
          _ = ENNReal.ofReal (2 * R₀) *
                ∫⁻ ω, (∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) ∂upperSemicircleMeasure := by
              have h_ind : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
                  upperSemicircle.indicator (fun _ ↦ ENNReal.ofReal (2 * R₀)) ω *
                    ∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) =
                  upperSemicircle.indicator (fun ω ↦
                    ENNReal.ofReal (2 * R₀) * ∫⁻ s : ℝ, ENNReal.ofReal (|g₁ (ω, s)| ^ 2)) := by
                ext ω
                by_cases hω : ω ∈ upperSemicircle
                · simp [hω]
                · simp [hω]
              rw [h_ind, upperSemicircleMeasure_def,
                lintegral_indicator measurableSet_upperSemicircle,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal (2 * R₀) * ∫⁻ p, ENNReal.ofReal (|g p| ^ 2) ∂sinogramMeasure := by
              rw [h_prod_g1]
              congr 1
              refine lintegral_congr_ae ?_
              filter_upwards [hg_ae.ae_eq_mk] with p hp
              have hp' : g p = g₁ p := hp
              rw [hp']
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) htot.ne
    exact h_fL2.integrable_mul h_G1L2
  rw [integral_mul_realDualRadonTransform_iterated h_prod_int]
  simp only [G, domainRadonFun_apply]
  rw [upperSemicircleMeasure_def, ← integral_indicator measurableSet_upperSemicircle]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ upperSemicircle
  · simp [hω]
  · simp [hω]

end PlanarRadonBackproj

/-! ### 4. Normal Operators $\mathcal{R}^\# \mathcal{R}$ and $(\mathcal{R}^\# \mathcal{R})^2$ -/

section RadonNormalOperators

/-- The normal operator $\mathcal{R}^\# \mathcal{R} : L^2(\Omega) \toL[\mathbb{R}] L^2(\Omega)$
appearing in Eq. `\eqref{eq:RadD}`. -/
noncomputable def radonNormalOp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (domainBackprojL hR₀ hΩ).comp (domainRadonL hR₀ hΩ)

/-- The squared normal operator
$(\mathcal{R}^\# \mathcal{R})^2 : L^2(\Omega) \toL[\mathbb{R}] L^2(\Omega)$
appearing in Eq. `\eqref{eq:RadD2}`. -/
noncomputable def backprojNormalOp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (radonNormalOp hR₀ hΩ).comp (radonNormalOp hR₀ hΩ)

/-- Inner product identity for $\mathcal{R}^\# \mathcal{R}$:
$\langle \mathcal{R}^\# \mathcal{R} f_1, f_2 \rangle_{L^2(\Omega)} =
  \langle \mathcal{R} f_1, \mathcal{R} f_2 \rangle_{L^2(S^1_+ \times \mathbb{R})}$. -/
theorem inner_radonNormalOp_eq_inner_domainRadonL {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪radonNormalOp hR₀ hΩ f₁, f₂⟫_ℝ =
      ⟪domainRadonL hR₀ hΩ f₁, domainRadonL hR₀ hΩ f₂⟫_ℝ := by
  rw [radonNormalOp, ContinuousLinearMap.comp_apply, real_inner_comm,
    ← inner_domainRadonL_eq_inner_domainBackprojL, real_inner_comm]

/-- Self-adjointness of `radonNormalOp`. -/
theorem inner_radonNormalOp_symm {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪radonNormalOp hR₀ hΩ f₁, f₂⟫_ℝ = ⟪f₁, radonNormalOp hR₀ hΩ f₂⟫_ℝ := by
  rw [inner_radonNormalOp_eq_inner_domainRadonL, real_inner_comm]
  calc ⟪domainRadonL hR₀ hΩ f₂, domainRadonL hR₀ hΩ f₁⟫_ℝ
      = ⟪radonNormalOp hR₀ hΩ f₂, f₁⟫_ℝ :=
        (inner_radonNormalOp_eq_inner_domainRadonL hR₀ hΩ f₂ f₁).symm
    _ = ⟪f₁, radonNormalOp hR₀ hΩ f₂⟫_ℝ := real_inner_comm _ _

/-- Nonnegativity of $\langle \mathcal{R}^\# \mathcal{R} f, f \rangle_{L^2(\Omega)}$. -/
theorem inner_radonNormalOp_self_nonneg {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    0 ≤ ⟪radonNormalOp hR₀ hΩ f, f⟫_ℝ := by
  rw [inner_radonNormalOp_eq_inner_domainRadonL]
  exact real_inner_self_nonneg

/-- Inner product identity for $(\mathcal{R}^\# \mathcal{R})^2$:
$\langle (\mathcal{R}^\# \mathcal{R})^2 f_1, f_2 \rangle_{L^2(\Omega)} =
  \langle \mathcal{R}^\# \mathcal{R} f_1, \mathcal{R}^\# \mathcal{R} f_2 \rangle_{L^2(\Omega)}$. -/
theorem inner_backprojNormalOp_eq_inner_radonNormalOp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪backprojNormalOp hR₀ hΩ f₁, f₂⟫_ℝ =
      ⟪radonNormalOp hR₀ hΩ f₁, radonNormalOp hR₀ hΩ f₂⟫_ℝ := by
  rw [backprojNormalOp, ContinuousLinearMap.comp_apply, inner_radonNormalOp_symm]

/-- Self-adjointness of `backprojNormalOp`. -/
theorem inner_backprojNormalOp_symm {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪backprojNormalOp hR₀ hΩ f₁, f₂⟫_ℝ = ⟪f₁, backprojNormalOp hR₀ hΩ f₂⟫_ℝ := by
  rw [inner_backprojNormalOp_eq_inner_radonNormalOp, real_inner_comm]
  calc ⟪radonNormalOp hR₀ hΩ f₂, radonNormalOp hR₀ hΩ f₁⟫_ℝ
      = ⟪backprojNormalOp hR₀ hΩ f₂, f₁⟫_ℝ :=
        (inner_backprojNormalOp_eq_inner_radonNormalOp hR₀ hΩ f₂ f₁).symm
    _ = ⟪f₁, backprojNormalOp hR₀ hΩ f₂⟫_ℝ := real_inner_comm _ _

/-- Nonnegativity of $\langle (\mathcal{R}^\# \mathcal{R})^2 f, f \rangle_{L^2(\Omega)}$. -/
theorem inner_backprojNormalOp_self_nonneg {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    0 ≤ ⟪backprojNormalOp hR₀ hΩ f, f⟫_ℝ := by
  rw [inner_backprojNormalOp_eq_inner_radonNormalOp]
  exact real_inner_self_nonneg

/-- Operator norm bound $\|\mathcal{R}^\# \mathcal{R}\| \le 4\pi R_0$. -/
theorem norm_radonNormalOp_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    ‖radonNormalOp hR₀ hΩ‖ ≤ 4 * Real.pi * R₀ := by
  calc ‖radonNormalOp hR₀ hΩ‖
      ≤ ‖domainBackprojL hR₀ hΩ‖ * ‖domainRadonL hR₀ hΩ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.sqrt (4 * Real.pi * R₀) * Real.sqrt (4 * Real.pi * R₀) :=
        mul_le_mul (norm_domainBackprojL_le hR₀ hΩ) (norm_domainRadonL_le hR₀ hΩ)
          (norm_nonneg _) (by positivity)
    _ = 4 * Real.pi * R₀ := Real.mul_self_sqrt (by positivity)

/-- Operator norm bound $\|(\mathcal{R}^\# \mathcal{R})^2\| \le (4\pi R_0)^2$. -/
theorem norm_backprojNormalOp_le {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀) :
    ‖backprojNormalOp hR₀ hΩ‖ ≤ (4 * Real.pi * R₀) ^ 2 := by
  calc ‖backprojNormalOp hR₀ hΩ‖
      ≤ ‖radonNormalOp hR₀ hΩ‖ * ‖radonNormalOp hR₀ hΩ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (4 * Real.pi * R₀) * (4 * Real.pi * R₀) :=
        mul_le_mul (norm_radonNormalOp_le hR₀ hΩ) (norm_radonNormalOp_le hR₀ hΩ)
          (norm_nonneg _) (by positivity)
    _ = (4 * Real.pi * R₀) ^ 2 := by ring

end RadonNormalOperators

end Papers.arxiv_2409_00037

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.FilteringSystem
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Observation Wiener Integrals and the Section 4 Span Lemma

This module formalizes the observation Wiener integral and the Section 4 span lemma of
`arXiv:2407.06386` (`main.tex:357-367`):

1. `sheetRectLpSubmodule`: the closed subspace of `Lp ℝ 2 posQuadMeasure` supported a.e. inside
   `sheetRect Z`, shown to coincide with the `L²`-closure of simple step functions on rectangles
   inside `sheetRect Z`.
2. `obsWienerLI` / `obsWienerInt`: the continuous linear observation Wiener integral
   `φ ↦ ∫_0^Z φ(ζ) U(dζ)` in `Lp ℝ 2 P`, extending `sheetRectIndicatorLp w ↦ U(w) - U₀`.
3. `mem_obsSpanSubmodule_iff` (§4 Span Lemma, `main.tex:358-363`) and
   `obsWienerInt_const_add_eq_iff`: coercivity and uniqueness showing
   `obsSpanSubmodule hN coeff Z = { c₀ • 1 + ∫_0^Z f(ζ) U(dζ) }`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

section ObservationSpan

private lemma lp_const_one_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : ‖Lp.const 2 P (1 : ℝ)‖ = 1 := by
  have hsq : ‖Lp.const 2 P (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun ω ↦ ⟪(Lp.const 2 P (1 : ℝ)) ω, (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
      rw [h1]; simp
    rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (Lp.const 2 P (1 : ℝ))])

private lemma norm_sheetRectIndicatorLp_sq (z : ℝ≥0 × ℝ≥0) :
    ‖sheetRectIndicatorLp z‖ ^ 2 = (z.1 : ℝ) * (z.2 : ℝ) := by
  rw [sheetRectIndicatorLp_def, ← real_inner_self_eq_norm_sq,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_sheetRect z)
      (measurableSet_sheetRect z) (posQuadMeasure_sheetRect_ne_top z)
      (posQuadMeasure_sheetRect_ne_top z),
    inter_self, measureReal_def, posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad z),
    volume_sheetRect, ENNReal.toReal_ofReal (by positivity)]

private lemma norm_sheetRectIndicatorLp (z : ℝ≥0 × ℝ≥0) :
    ‖sheetRectIndicatorLp z‖ = Real.sqrt ((z.1 : ℝ) * (z.2 : ℝ)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sheetRectIndicatorLp_sq]

private lemma setIntegral_abs_Lp_le (z : ℝ≥0 × ℝ≥0) (φ : Lp ℝ 2 posQuadMeasure) :
    ∫ p in sheetRect z, |(φ : ℝ × ℝ → ℝ) p| ∂posQuadMeasure ≤
      Real.sqrt ((z.1 : ℝ) * (z.2 : ℝ)) * ‖φ‖ := by
  let ψ : Lp ℝ 2 posQuadMeasure := (Lp.memLp φ).norm.toLp (fun p ↦ ‖(φ : ℝ × ℝ → ℝ) p‖)
  have hinner : ∫ p in sheetRect z, |(φ : ℝ × ℝ → ℝ) p| ∂posQuadMeasure =
      ⟪sheetRectIndicatorLp z, ψ⟫_ℝ := by
    rw [sheetRectIndicatorLp_def, L2.inner_indicatorConstLp_one (measurableSet_sheetRect z)
      (posQuadMeasure_sheetRect_ne_top z)]
    refine setIntegral_congr_ae (measurableSet_sheetRect z) ?_
    filter_upwards [(Lp.memLp φ).norm.coeFn_toLp] with p hp _
    rw [hp, Real.norm_eq_abs]
  have hnψ : ‖ψ‖ = ‖φ‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable φ)]
  rw [hinner, ← norm_sheetRectIndicatorLp z, ← hnψ]
  exact (abs_real_inner_le_norm _ _).trans' (le_abs_self _)

private lemma bochnerIntegral_mem_closedSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P)))
    {μ : Measure (ℝ × ℝ)} {s : Set (ℝ × ℝ)}
    {g : ℝ × ℝ → Lp ℝ 2 P} (hg : IntegrableOn g s μ)
    (hmem : ∀ᵐ p ∂(μ.restrict s), g p ∈ K) :
    (∫ p in s, g p ∂μ) ∈ K := by
  rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro W hW
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ W
  have hcomp := L.integral_comp_comm hg
  have hrew : ∀ᵐ p ∂(μ.restrict s), L (g p) = 0 := by
    filter_upwards [hmem] with p hp
    change ⟪W, g p⟫_ℝ = 0
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K W).mp hW _ hp
  have hL0 : L (∫ p in s, g p ∂μ) = 0 := by
    rw [← hcomp]
    exact integral_eq_zero_of_ae hrew
  change ⟪W, ∫ p in s, g p ∂μ⟫_ℝ = 0 at hL0
  exact hL0

theorem memLp_sheetRect_mul_coeff {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ u, |g u| ≤ M) (z : ℝ≥0 × ℝ≥0) (φ : Lp ℝ 2 posQuadMeasure) :
    MemLp ((sheetRect z).indicator fun p ↦ (φ : ℝ × ℝ → ℝ) p * g (toNNPair p))
      2 posQuadMeasure := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g z)) (hM z)
  have haes : AEStronglyMeasurable
      ((sheetRect z).indicator fun p ↦ (φ : ℝ × ℝ → ℝ) p * g (toNNPair p)) posQuadMeasure :=
    ((Lp.aestronglyMeasurable φ).mul
      (hg.comp measurable_toNNPair).aestronglyMeasurable).indicator (measurableSet_sheetRect z)
  have hnorm_le :
      (fun p ↦ ‖((sheetRect z).indicator
        fun q ↦ (φ : ℝ × ℝ → ℝ) q * g (toNNPair q)) p‖) ≤ᵐ[posQuadMeasure]
        fun p ↦ M * ‖(φ : ℝ × ℝ → ℝ) p‖ := by
    refine .of_forall fun p ↦ ?_
    dsimp only
    by_cases hp : p ∈ sheetRect z
    · rw [indicator_of_mem hp, norm_mul, mul_comm]
      simp only [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    · rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  have hsm : MemLp (fun p ↦ M * ‖(φ : ℝ × ℝ → ℝ) p‖) 2 posQuadMeasure :=
    (Lp.memLp φ).norm.const_mul M
  exact hsm.mono' haes hnorm_le

private lemma integrableOn_obsDrift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ u, |g u| ≤ M) {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P}
    (hY : Continuous Y) (z : ℝ≥0 × ℝ≥0) (φ : Lp ℝ 2 posQuadMeasure) :
    IntegrableOn (fun p ↦ ((φ : ℝ × ℝ → ℝ) p * g (toNNPair p)) • Y (toNNPair p))
      (sheetRect z) posQuadMeasure := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g z)) (hM z)
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc 0 z.1 ×ˢ Icc 0 z.2 := by ext u; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hY.continuousOn
  have haes : AEStronglyMeasurable
      (fun p ↦ ((φ : ℝ × ℝ → ℝ) p * g (toNNPair p)) • Y (toNNPair p))
      (posQuadMeasure.restrict (sheetRect z)) :=
    ((Lp.aestronglyMeasurable φ).restrict.mul
      (hg.comp measurable_toNNPair).aestronglyMeasurable.restrict).smul
      (hY.comp continuous_toNNPair).aestronglyMeasurable.restrict
  have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top z).lt_top⟩
  have hφ_int : Integrable (fun p ↦ (M * C) * ‖(φ : ℝ × ℝ → ℝ) p‖)
      (posQuadMeasure.restrict (sheetRect z)) :=
    ((Lp.memLp φ).norm.mono_measure Measure.restrict_le_self |>.integrable one_le_two).const_mul _
  refine ⟨haes, hφ_int.hasFiniteIntegral.mono' ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
  have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
  rw [norm_smul, norm_mul, mul_assoc]
  simp only [Real.norm_eq_abs]
  calc |(φ : ℝ × ℝ → ℝ) p| * (|g (toNNPair p)| * ‖Y (toNNPair p)‖)
      ≤ |(φ : ℝ × ℝ → ℝ) p| * (M * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hC _ ⟨⟨bot_le, bot_le⟩, hpz⟩)
          (norm_nonneg _) hM0) (abs_nonneg _)
    _ = M * C * |(φ : ℝ × ℝ → ℝ) p| := by ring

/-- Closed subspace of `Lp ℝ 2 posQuadMeasure` supported a.e. inside `sheetRect Z`. -/
def sheetRectLpSubmodule (Z : ℝ≥0 × ℝ≥0) : Submodule ℝ (Lp ℝ 2 posQuadMeasure) where
  carrier := { φ : Lp ℝ 2 posQuadMeasure |
    ∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect Z → (φ : ℝ × ℝ → ℝ) p = 0 }
  zero_mem' := by
    change ∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect Z → ((0 : Lp ℝ 2 posQuadMeasure) : ℝ × ℝ → ℝ) p = 0
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := posQuadMeasure)] with p hp _
    exact hp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [Lp.coeFn_add a b, ha, hb] with p hadd hpa hpb hnot
    rw [hadd, Pi.add_apply, hpa hnot, hpb hnot, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    filter_upwards [Lp.coeFn_smul c a, ha] with p hsmul hpa hnot
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hpa hnot, mul_zero]

theorem mem_sheetRectLpSubmodule {Z : ℝ≥0 × ℝ≥0} {φ : Lp ℝ 2 posQuadMeasure} :
    φ ∈ sheetRectLpSubmodule Z ↔
      ∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect Z → (φ : ℝ × ℝ → ℝ) p = 0 := by rfl

theorem sheetRectLpSubmodule_mono {Z₁ Z₂ : ℝ≥0 × ℝ≥0} (hZ : Z₁ ≤ Z₂) :
    sheetRectLpSubmodule Z₁ ≤ sheetRectLpSubmodule Z₂ := by
  intro φ hφ
  rw [mem_sheetRectLpSubmodule] at hφ ⊢
  filter_upwards [hφ] with p hp hnot
  exact hp fun hmem ↦ hnot (sheetRect_mono hZ hmem)

private def restrictRectLM (Z : ℝ≥0 × ℝ≥0) :
    Lp ℝ 2 posQuadMeasure →ₗ[ℝ] Lp ℝ 2 posQuadMeasure where
  toFun φ := ((Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet).toLp _
  map_add' φ ψ := by
    refine Lp.ext ?_
    have h1 := ((Lp.memLp (φ + ψ)).indicator (measurableSet_sheetRect Z).nullMeasurableSet)
    have h2 := ((Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet)
    have h3 := ((Lp.memLp ψ).indicator (measurableSet_sheetRect Z).nullMeasurableSet)
    filter_upwards [h1.coeFn_toLp, Lp.coeFn_add (h2.toLp _) (h3.toLp _), h2.coeFn_toLp,
      h3.coeFn_toLp, Lp.coeFn_add φ ψ] with p hp1 hp2 hp3 hp4 hadd
    rw [hp1, hp2, Pi.add_apply, hp3, hp4]
    by_cases hp : p ∈ sheetRect Z
    · simp only [indicator_of_mem hp]
      exact hadd
    · simp only [indicator_of_notMem hp, add_zero]
  map_smul' c φ := by
    refine Lp.ext ?_
    have h1 := ((Lp.memLp (c • φ)).indicator (measurableSet_sheetRect Z).nullMeasurableSet)
    have h2 := ((Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet)
    filter_upwards [h1.coeFn_toLp, Lp.coeFn_smul c (h2.toLp _), h2.coeFn_toLp,
      Lp.coeFn_smul c φ] with p hp1 hp2 hp3 hsmul
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hp2 ⊢
    rw [hp1, hp2, hp3]
    by_cases hp : p ∈ sheetRect Z
    · simp only [indicator_of_mem hp]
      exact hsmul
    · simp only [indicator_of_notMem hp, mul_zero]

private def restrictRectCLM (Z : ℝ≥0 × ℝ≥0) :
    Lp ℝ 2 posQuadMeasure →L[ℝ] Lp ℝ 2 posQuadMeasure :=
  LinearMap.mkContinuous (restrictRectLM Z) 1 fun φ ↦ by
    change ‖((Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet).toLp _‖ ≤
      1 * ‖φ‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp φ).eLpNorm_lt_top.ne
      (eLpNorm_indicator_le _ (measurableSet_sheetRect Z).nullMeasurableSet)

private lemma coeFn_restrictRectCLM (Z : ℝ≥0 × ℝ≥0) (φ : Lp ℝ 2 posQuadMeasure) :
    (restrictRectCLM Z φ : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure]
      (sheetRect Z).indicator (φ : ℝ × ℝ → ℝ) :=
  ((Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet).coeFn_toLp

theorem isClosed_sheetRectLpSubmodule (Z : ℝ≥0 × ℝ≥0) :
    IsClosed (sheetRectLpSubmodule Z : Set (Lp ℝ 2 posQuadMeasure)) := by
  have heq : (sheetRectLpSubmodule Z : Set (Lp ℝ 2 posQuadMeasure)) =
      { φ | restrictRectCLM Z φ = φ } := by
    ext φ
    rw [SetLike.mem_coe, mem_sheetRectLpSubmodule]
    change (∀ᵐ p ∂posQuadMeasure, p ∉ sheetRect Z → (φ : ℝ × ℝ → ℝ) p = 0) ↔
      restrictRectCLM Z φ = φ
    constructor
    · intro hφ
      refine Lp.ext ?_
      filter_upwards [coeFn_restrictRectCLM Z φ, hφ] with p hp hp0
      rw [hp]
      by_cases hmem : p ∈ sheetRect Z
      · simp [hmem]
      · simp [hmem, hp0 hmem]
    · intro hfix
      have hfn : (restrictRectCLM Z φ : ℝ × ℝ → ℝ) = (φ : ℝ × ℝ → ℝ) :=
        congrArg (fun ψ : Lp ℝ 2 posQuadMeasure ↦ (ψ : ℝ × ℝ → ℝ)) hfix
      filter_upwards [coeFn_restrictRectCLM Z φ] with p hp1 hnot
      rw [← hfn, hp1, indicator_of_notMem hnot]
  rw [heq]
  exact isClosed_eq (restrictRectCLM Z).continuous continuous_id

theorem sheetRectLpSubmodule_eq_topologicalClosure (Z : ℝ≥0 × ℝ≥0) :
    sheetRectLpSubmodule Z = (Submodule.span ℝ
      { x : Lp ℝ 2 posQuadMeasure | ∃ r : RectParam, rectSet r ⊆ sheetRect Z ∧
        x = rectIndicatorLp r }).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    rw [mem_sheetRectLpSubmodule] at hφ
    exact mem_topologicalClosure_span_rectIndicatorLp_of_ae_zero_outside Z hφ
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_sheetRectLpSubmodule Z)
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, mem_sheetRectLpSubmodule, rectIndicatorLp_def]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_rectSet r)
      (hμs := posQuadMeasure_rectSet_ne_top r) (c := (1 : ℝ))] with p hp hnot
    rw [hp, indicator_of_notMem fun h ↦ hnot (hr h)]

theorem sheetRectFuncLp_mem_sheetRectLpSubmodule (z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    sheetRectFuncLp z f ∈ sheetRectLpSubmodule z :=
  sheetRectFuncLp_ae_zero_outside z f

theorem sheetRectFuncLp_coe_eq_self {Z : ℝ≥0 × ℝ≥0} {φ : Lp ℝ 2 posQuadMeasure}
    (hφ : φ ∈ sheetRectLpSubmodule Z) :
    sheetRectFuncLp Z (φ : ℝ × ℝ → ℝ) = φ := by
  rw [mem_sheetRectLpSubmodule] at hφ
  have hmem : MemLp ((sheetRect Z).indicator (φ : ℝ × ℝ → ℝ)) 2 posQuadMeasure :=
    (Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet
  rw [sheetRectFuncLp_of_memLp hmem]
  refine Lp.ext ?_
  filter_upwards [hmem.coeFn_toLp, hφ] with p hp hp0
  rw [hp]
  by_cases hmemp : p ∈ sheetRect Z
  · simp [hmemp]
  · simp [hmemp, hp0 hmemp]

/-- Continuous linear observation Wiener integral `φ ↦ ∫_0^Z φ(ζ) U(dζ)` on
`Lp ℝ 2 posQuadMeasure`. -/
def obsWienerLI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 posQuadMeasure →L[ℝ] Lp ℝ 2 P :=
  let MG := coeff.exists_nonneg_bound_G.choose
  let hMG := coeff.exists_nonneg_bound_G.choose_spec
  let MD := coeff.exists_nonneg_bound_D.choose
  let hMD := coeff.exists_nonneg_bound_D.choose_spec
  let hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) Z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) Z = Icc 0 Z.1 ×ˢ Icc 0 Z.2 := by ext u; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  let CY := (hcomp.exists_bound_of_continuousOn (continuous_signalL2 hN coeff).continuousOn).choose
  let hCY :=
    (hcomp.exists_bound_of_continuousOn (continuous_signalL2 hN coeff).continuousOn).choose_spec
  have hCY0 : 0 ≤ CY := le_trans (norm_nonneg _) (hCY Z ⟨⟨bot_le, bot_le⟩, le_rfl⟩)
  LinearMap.mkContinuous
    { toFun φ :=
        (∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
          signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) +
          sheetWienerInt hN.sheet₂ Z (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))
      map_add' φ ψ := by
        have hintφ := integrableOn_obsDrift coeff.measurable_G hMG.2
          (continuous_signalL2 hN coeff) Z φ
        have hintψ := integrableOn_obsDrift coeff.measurable_G hMG.2
          (continuous_signalL2 hN coeff) Z ψ
        have hdrift :
            ∫ p in sheetRect Z, ((⇑(φ + ψ) p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure =
            (∫ p in sheetRect Z, ((φ p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure) +
            ∫ p in sheetRect Z, ((ψ p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure := by
          rw [← integral_add hintφ hintψ]
          refine setIntegral_congr_ae (measurableSet_sheetRect Z) ?_
          filter_upwards [Lp.coeFn_add φ ψ] with p hp _
          rw [hp, Pi.add_apply, add_mul, add_smul]
        have hmφ := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z φ
        have hmψ := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z ψ
        have hmφψ := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z (φ + ψ)
        have hwiener :
            sheetWienerInt hN.sheet₂ Z (fun p ↦ ⇑(φ + ψ) p * coeff.D (toNNPair p)) =
              sheetWienerInt hN.sheet₂ Z (fun p ↦ φ p * coeff.D (toNNPair p)) +
              sheetWienerInt hN.sheet₂ Z (fun p ↦ ψ p * coeff.D (toNNPair p)) := by
          rw [sheetWienerInt_def, sheetWienerInt_def, sheetWienerInt_def, ← map_add]
          congr 1
          rw [sheetRectFuncLp_of_memLp hmφψ, sheetRectFuncLp_of_memLp hmφ,
            sheetRectFuncLp_of_memLp hmψ]
          refine Lp.ext ?_
          filter_upwards [hmφψ.coeFn_toLp, Lp.coeFn_add (hmφ.toLp _) (hmψ.toLp _),
            hmφ.coeFn_toLp, hmψ.coeFn_toLp, Lp.coeFn_add φ ψ] with p h1 h2 h3 h4 hadd
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases hp : p ∈ sheetRect Z
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
              hadd, Pi.add_apply, add_mul]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
              Set.indicator_of_notMem hp, add_zero]
        rw [hdrift, hwiener]
        abel
      map_smul' c φ := by
        have hintφ := integrableOn_obsDrift coeff.measurable_G hMG.2
          (continuous_signalL2 hN coeff) Z φ
        have hdrift :
            ∫ p in sheetRect Z, ((⇑(c • φ) p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure =
            c • ∫ p in sheetRect Z, ((φ p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure := by
          rw [← integral_smul]
          refine setIntegral_congr_ae (measurableSet_sheetRect Z) ?_
          filter_upwards [Lp.coeFn_smul c φ] with p hp _
          rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul]
        have hmφ := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z φ
        have hmcφ := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z (c • φ)
        have hwiener :
            sheetWienerInt hN.sheet₂ Z (fun p ↦ ⇑(c • φ) p * coeff.D (toNNPair p)) =
              c • sheetWienerInt hN.sheet₂ Z (fun p ↦ φ p * coeff.D (toNNPair p)) := by
          rw [sheetWienerInt_def, sheetWienerInt_def, ← map_smul]
          congr 1
          rw [sheetRectFuncLp_of_memLp hmcφ, sheetRectFuncLp_of_memLp hmφ]
          refine Lp.ext ?_
          filter_upwards [hmcφ.coeFn_toLp, Lp.coeFn_smul c (hmφ.toLp _), hmφ.coeFn_toLp,
            Lp.coeFn_smul c φ] with p h1 h2 h3 hsmul
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          by_cases hp : p ∈ sheetRect Z
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hsmul, Pi.smul_apply,
              smul_eq_mul, mul_assoc]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
        rw [hdrift, hwiener, RingHom.id_apply, smul_add] }
    (MG * CY * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ)) + MD)
    fun φ ↦ by
      have h1 : ‖∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
          signalL2 hN coeff (toNNPair p) ∂posQuadMeasure‖ ≤
          MG * CY * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ)) * ‖φ‖ := by
        have hint_abs : IntegrableOn (fun p ↦ (MG * CY) * |(φ : ℝ × ℝ → ℝ) p|)
            (sheetRect Z) posQuadMeasure := by
          have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect Z)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top Z).lt_top⟩
          exact ((Lp.memLp φ).norm.mono_measure Measure.restrict_le_self |>.integrable
            one_le_two).congr (ae_of_all _ fun p ↦ by dsimp only; rw [Real.norm_eq_abs])
            |>.const_mul _
        have hle : ‖∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
            signalL2 hN coeff (toNNPair p) ∂posQuadMeasure‖ ≤
            ∫ p in sheetRect Z, (MG * CY) * |(φ : ℝ × ℝ → ℝ) p| ∂posQuadMeasure := by
          refine norm_integral_le_of_norm_le hint_abs ?_
          filter_upwards [ae_restrict_mem (measurableSet_sheetRect Z)] with p hp
          have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
          rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |(φ : ℝ × ℝ → ℝ) p| * |coeff.G (toNNPair p)| * ‖signalL2 hN coeff (toNNPair p)‖
              ≤ |(φ : ℝ × ℝ → ℝ) p| * MG * CY :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hMG.2 _) (abs_nonneg _))
                  (hCY _ ⟨⟨bot_le, bot_le⟩, hpz⟩) (norm_nonneg _)
                  (mul_nonneg (abs_nonneg _) hMG.1)
            _ = MG * CY * |(φ : ℝ × ℝ → ℝ) p| := by ring
        rw [integral_const_mul] at hle
        refine hle.trans ?_
        exact (mul_le_mul_of_nonneg_left (setIntegral_abs_Lp_le Z φ)
          (mul_nonneg hMG.1 hCY0)).trans_eq (mul_assoc _ _ _).symm
      have h2 : ‖sheetWienerInt hN.sheet₂ Z (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))‖ ≤
          MD * ‖φ‖ := by
        have hm := memLp_sheetRect_mul_coeff coeff.measurable_D hMD.2 Z φ
        have hsq : ‖sheetWienerInt hN.sheet₂ Z
            (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))‖ ^ 2 ≤ (MD * ‖φ‖) ^ 2 := by
          rw [norm_sheetWienerInt_sq hN.sheet₂ hm, mul_pow]
          have hφ_sq : ∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure ≤
              ‖φ‖ ^ 2 := by
            have hinner_sq : ‖φ‖ ^ 2 = ∫ p, ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae (.of_forall fun p ↦ ?_)
              dsimp only
              rw [RCLike.inner_apply, conj_trivial, sq]
            rw [hinner_sq, ← integral_indicator (measurableSet_sheetRect Z)]
            refine integral_mono_ae
              ((Lp.memLp φ).integrable_sq.indicator (measurableSet_sheetRect Z))
              (Lp.memLp φ).integrable_sq (ae_of_all _ fun p ↦ ?_)
            dsimp only
            by_cases hp : p ∈ sheetRect Z
            · simp [hp]
            · simp [hp, sq_nonneg]
          have hint_lhs : Integrable (fun p ↦ ((φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) ^ 2)
              (posQuadMeasure.restrict (sheetRect Z)) := by
            refine (hm.integrable_sq.mono_measure Measure.restrict_le_self).congr ?_
            filter_upwards [ae_restrict_mem (measurableSet_sheetRect Z)] with p hp
            simp [indicator_of_mem hp]
          have hint_rhs : Integrable (fun p ↦ MD ^ 2 * ((φ : ℝ × ℝ → ℝ) p) ^ 2)
              (posQuadMeasure.restrict (sheetRect Z)) :=
            ((Lp.memLp φ).integrable_sq.mono_measure Measure.restrict_le_self).const_mul _
          calc ∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) ^ 2 ∂posQuadMeasure
              ≤ ∫ p in sheetRect Z, MD ^ 2 * ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure := by
                refine integral_mono_ae hint_lhs hint_rhs (ae_of_all _ fun p ↦ ?_)
                dsimp only
                rw [mul_pow, mul_comm (MD ^ 2)]
                refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg _)
                rw [abs_of_nonneg hMD.1]
                exact hMD.2 (toNNPair p)
            _ = MD ^ 2 * ∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure :=
                integral_const_mul _ _
            _ ≤ MD ^ 2 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hφ_sq (sq_nonneg _)
        exact le_of_sq_le_sq hsq (mul_nonneg hMD.1 (norm_nonneg _))
      calc ‖(∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) +
            sheetWienerInt hN.sheet₂ Z (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))‖
          ≤ ‖∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
              signalL2 hN coeff (toNNPair p) ∂posQuadMeasure‖ +
            ‖sheetWienerInt hN.sheet₂ Z (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))‖ :=
            norm_add_le _ _
        _ ≤ MG * CY * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ)) * ‖φ‖ + MD * ‖φ‖ := add_le_add h1 h2
        _ = (MG * CY * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ)) + MD) * ‖φ‖ := by ring

theorem obsWienerLI_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) (φ : Lp ℝ 2 posQuadMeasure) :
    obsWienerLI hN coeff Z φ =
      (∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
        signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) +
        sheetWienerInt hN.sheet₂ Z (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) := by rfl

/-- Observation Wiener integral `∫_0^Z f(ζ) U(dζ)` in `Lp ℝ 2 P` (`main.tex:361`). -/
def obsWienerInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) : Lp ℝ 2 P :=
  obsWienerLI hN coeff Z (sheetRectFuncLp Z f)

theorem obsWienerInt_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    obsWienerInt hN coeff Z f = obsWienerLI hN coeff Z (sheetRectFuncLp Z f) := by rfl

theorem obsWienerInt_eq_add_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {Z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect Z).indicator f) 2 posQuadMeasure) :
    obsWienerInt hN coeff Z f =
      (∫ p in sheetRect Z, (f p * coeff.G (toNNPair p)) •
        signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) +
      sheetWienerInt hN.sheet₂ Z (fun p ↦ f p * coeff.D (toNNPair p)) := by
  obtain ⟨MD, hMD0, hD⟩ := coeff.exists_nonneg_bound_D
  have hcoe : (sheetRectFuncLp Z f : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure] (sheetRect Z).indicator f := by
    rw [sheetRectFuncLp_of_memLp hf]
    exact hf.coeFn_toLp
  rw [obsWienerInt_def, obsWienerLI_apply]
  have h1 : ∫ p in sheetRect Z, ((sheetRectFuncLp Z f : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure =
      ∫ p in sheetRect Z, (f p * coeff.G (toNNPair p)) •
        signalL2 hN coeff (toNNPair p) ∂posQuadMeasure := by
    refine setIntegral_congr_ae (measurableSet_sheetRect Z) ?_
    filter_upwards [hcoe] with p hp hmem
    rw [hp, indicator_of_mem hmem]
  have hm1 := memLp_sheetRect_mul_coeff coeff.measurable_D hD Z (sheetRectFuncLp Z f)
  have hm2 : MemLp ((sheetRect Z).indicator fun p ↦ f p * coeff.D (toNNPair p))
      2 posQuadMeasure := by
    have haes : AEStronglyMeasurable ((sheetRect Z).indicator fun p ↦ f p * coeff.D (toNNPair p))
        posQuadMeasure := by
      have hind : ((sheetRect Z).indicator fun p ↦ f p * coeff.D (toNNPair p)) =
          fun p ↦ ((sheetRect Z).indicator f p) * coeff.D (toNNPair p) := by
        ext p; by_cases hp : p ∈ sheetRect Z <;> simp [hp]
      rw [hind]
      exact hf.aestronglyMeasurable.mul
        (coeff.measurable_D.comp measurable_toNNPair).aestronglyMeasurable
    have hbd : (fun p ↦ ‖((sheetRect Z).indicator fun q ↦ f q * coeff.D (toNNPair q)) p‖) ≤ᵐ[
        posQuadMeasure] fun p ↦ MD * ‖(sheetRect Z).indicator f p‖ := by
      refine .of_forall fun p ↦ ?_
      dsimp only
      by_cases hp : p ∈ sheetRect Z
      · rw [indicator_of_mem hp, indicator_of_mem hp, norm_mul, mul_comm]
        simp only [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _)
      · rw [indicator_of_notMem hp, norm_zero]
        exact mul_nonneg hMD0 (norm_nonneg _)
    exact (hf.norm.const_mul MD).mono' haes hbd
  have h2 : sheetWienerInt hN.sheet₂ Z
      (fun p ↦ (sheetRectFuncLp Z f : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) =
      sheetWienerInt hN.sheet₂ Z (fun p ↦ f p * coeff.D (toNNPair p)) := by
    rw [sheetWienerInt_def, sheetWienerInt_def, sheetRectFuncLp_of_memLp hm1,
      sheetRectFuncLp_of_memLp hm2]
    congr 1
    refine Lp.ext ?_
    filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp, hcoe] with p hpa hpb hpc
    rw [hpa, hpb]
    by_cases hp : p ∈ sheetRect Z
    · simp [hp, hpc]
    · simp [hp]
  rw [h1, h2]

private lemma obsWienerLI_apply_sheetRectIndicatorLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {w Z : ℝ≥0 × ℝ≥0} (hw : w ≤ Z) :
    obsWienerLI hN coeff Z (sheetRectIndicatorLp w) =
      obsL2 hN coeff w - (let _ := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀) := by
  have := hN.isProbabilityMeasure
  obtain ⟨_, _, hD⟩ := coeff.exists_nonneg_bound_D
  rw [obsWienerLI_apply]
  have hcoe : (sheetRectIndicatorLp w : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure]
      (sheetRect w).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [sheetRectIndicatorLp_def]
    exact indicatorConstLp_coeFn
  have h1 : ∫ p in sheetRect Z, ((sheetRectIndicatorLp w : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure =
      driftIntLp coeff.G (signalL2 hN coeff) w := by
    have hae : ∀ᵐ p ∂posQuadMeasure, p ∈ sheetRect Z →
        ((sheetRectIndicatorLp w : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
          signalL2 hN coeff (toNNPair p) =
        (sheetRect w).indicator (fun p ↦ coeff.G (toNNPair p) •
          signalL2 hN coeff (toNNPair p)) p := by
      filter_upwards [hcoe] with p hp _
      rw [hp]
      by_cases hpw : p ∈ sheetRect w <;> simp [hpw]
    rw [setIntegral_congr_ae (measurableSet_sheetRect Z) hae,
      setIntegral_indicator (measurableSet_sheetRect w),
      inter_eq_right.mpr (sheetRect_mono hw), driftIntLp_def]
  have h2 : sheetWienerInt hN.sheet₂ Z
      (fun p ↦ (sheetRectIndicatorLp w : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) =
      sheetWienerInt hN.sheet₂ w (fun p ↦ coeff.D (toNNPair p)) := by
    have hmZ := memLp_sheetRect_mul_coeff coeff.measurable_D hD Z (sheetRectIndicatorLp w)
    have hmw : MemLp ((sheetRect w).indicator fun p ↦ coeff.D (toNNPair p)) 2 posQuadMeasure :=
      memLp_indicator_sheetRect_of_bounded w
        (coeff.measurable_D.comp measurable_toNNPair).aestronglyMeasurable.restrict
        fun p _ ↦ hD _
    rw [sheetWienerInt_def, sheetWienerInt_def, sheetRectFuncLp_of_memLp hmZ,
      sheetRectFuncLp_of_memLp hmw]
    congr 1
    refine Lp.ext ?_
    filter_upwards [hmZ.coeFn_toLp, hmw.coeFn_toLp, hcoe] with p hp1 hp2 hp3
    rw [hp1, hp2]
    by_cases hpZ : p ∈ sheetRect Z <;> by_cases hpw : p ∈ sheetRect w
    · simp [hpZ, hpw, hp3]
    · simp [hpZ, hpw, hp3]
    · exact False.elim (hpZ (sheetRect_mono hw hpw))
    · simp [hpZ, hpw]
  rw [h1, h2, obsL2_def]
  abel

theorem obsWienerInt_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    obsWienerInt hN coeff z (fun _ ↦ 1) =
      obsL2 hN coeff z - (let _ := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀) := by
  have hm : MemLp ((sheetRect z).indicator fun _ ↦ (1 : ℝ)) 2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded z aestronglyMeasurable_const (C := 1) fun _ _ ↦ by norm_num
  have hfn : sheetRectFuncLp z (fun _ ↦ 1) = sheetRectIndicatorLp z := by
    rw [sheetRectFuncLp_of_memLp hm, sheetRectIndicatorLp_def]
    refine Lp.ext ?_
    filter_upwards [hm.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect z)
      (hμs := posQuadMeasure_sheetRect_ne_top z) (c := (1 : ℝ))] with p h1 h2
    exact h1.trans h2.symm
  rw [obsWienerInt_def, hfn, obsWienerLI_apply_sheetRectIndicatorLp hN coeff le_rfl]

theorem obsWienerLI_eq_of_mem_sheetRectLpSubmodule {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {Z₁ Z₂ : ℝ≥0 × ℝ≥0} (hZ : Z₁ ≤ Z₂) {φ : Lp ℝ 2 posQuadMeasure}
    (hφ : φ ∈ sheetRectLpSubmodule Z₁) :
    obsWienerLI hN coeff Z₁ φ = obsWienerLI hN coeff Z₂ φ := by
  obtain ⟨_, _, hD⟩ := coeff.exists_nonneg_bound_D
  rw [obsWienerLI_apply, obsWienerLI_apply]
  rw [mem_sheetRectLpSubmodule] at hφ
  have h1 : ∫ p in sheetRect Z₁, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure =
      ∫ p in sheetRect Z₂, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
        signalL2 hN coeff (toNNPair p) ∂posQuadMeasure := by
    have hsub := sheetRect_mono hZ
    rw [← integral_indicator (measurableSet_sheetRect Z₁),
      ← integral_indicator (measurableSet_sheetRect Z₂)]
    refine integral_congr_ae ?_
    filter_upwards [hφ] with p hp
    by_cases hp1 : p ∈ sheetRect Z₁
    · simp [hp1, hsub hp1]
    · by_cases hp2 : p ∈ sheetRect Z₂
      · simp [hp1, hp2, hp hp1]
      · simp [hp1, hp2]
  have h2 : sheetWienerInt hN.sheet₂ Z₁ (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) =
      sheetWienerInt hN.sheet₂ Z₂ (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) := by
    have hm1 := memLp_sheetRect_mul_coeff coeff.measurable_D hD Z₁ φ
    have hm2 := memLp_sheetRect_mul_coeff coeff.measurable_D hD Z₂ φ
    rw [sheetWienerInt_def, sheetWienerInt_def, sheetRectFuncLp_of_memLp hm1,
      sheetRectFuncLp_of_memLp hm2]
    congr 1
    refine Lp.ext ?_
    filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp, hφ] with p hp1 hp2 hp0
    rw [hp1, hp2]
    by_cases hmem1 : p ∈ sheetRect Z₁
    · simp [hmem1, sheetRect_mono hZ hmem1]
    · by_cases hmem2 : p ∈ sheetRect Z₂
      · simp [hmem1, hmem2, hp0 hmem1]
      · simp [hmem1, hmem2]
  rw [h1, h2]

theorem obsWienerLI_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0)
    {φ : Lp ℝ 2 posQuadMeasure} (hφ : φ ∈ sheetRectLpSubmodule Z) :
    obsWienerLI hN coeff Z φ ∈ obsSpanSubmodule hN coeff Z := by
  have := hN.isProbabilityMeasure
  let L := obsWienerLI hN coeff Z
  let K : Submodule ℝ (Lp ℝ 2 posQuadMeasure) := (obsSpanSubmodule hN coeff Z).comap L.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 posQuadMeasure)) :=
    (isClosed_obsSpanSubmodule hN coeff Z).preimage L.continuous
  have hspan : Submodule.span ℝ { x : Lp ℝ 2 posQuadMeasure |
      ∃ r : RectParam, rectSet r ⊆ sheetRect Z ∧ x = rectIndicatorLp r } ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    change L (rectIndicatorLp r) ∈ obsSpanSubmodule hN coeff Z
    by_cases hdeg : r.1.1 = r.1.2.1 ∨ r.1.2.2.1 = r.1.2.2.2
    · have hz : rectIndicatorLp r = 0 := by
        rw [rectIndicatorLp_def]
        refine Lp.ext ?_
        have hempty : rectSet r = ∅ := by
          rw [rectSet_def]; rcases hdeg with h | h <;> simp [h]
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_rectSet r)
            (hμs := posQuadMeasure_rectSet_ne_top r) (c := (1 : ℝ)),
          Lp.coeFn_zero (E := ℝ) (p := 2) (μ := posQuadMeasure)] with p hp1 hp2
        rw [hp1, hp2, hempty, indicator_empty, Pi.zero_apply]
      rw [hz, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := not_or.mp hdeg
      have hlt1 : r.1.1 < r.1.2.1 := lt_of_le_of_ne r.2.1 h1
      have hlt2 : r.1.2.2.1 < r.1.2.2.2 := lt_of_le_of_ne r.2.2 h2
      have hbd_in : ((r.1.2.1 : ℝ), (r.1.2.2.2 : ℝ)) ∈ rectSet r := by
        rw [mem_rectSet]
        exact ⟨⟨NNReal.coe_lt_coe.mpr hlt1, le_rfl⟩, ⟨NNReal.coe_lt_coe.mpr hlt2, le_rfl⟩⟩
      have hbd_Z := hr hbd_in
      rw [mem_sheetRect] at hbd_Z
      have h1Z : r.1.2.1 ≤ Z.1 := NNReal.coe_le_coe.mp hbd_Z.1.2
      have h2Z : r.1.2.2.2 ≤ Z.2 := NNReal.coe_le_coe.mp hbd_Z.2.2
      have hdec : rectIndicatorLp r =
          sheetRectIndicatorLp (r.1.2.1, r.1.2.2.2) - sheetRectIndicatorLp (r.1.1, r.1.2.2.2) -
            sheetRectIndicatorLp (r.1.2.1, r.1.2.2.1) +
            sheetRectIndicatorLp (r.1.1, r.1.2.2.1) := by
        rw [rectIndicatorLp_def, sheetRectIndicatorLp_def, sheetRectIndicatorLp_def,
          sheetRectIndicatorLp_def, sheetRectIndicatorLp_def]
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_rectSet r)
            (hμs := posQuadMeasure_rectSet_ne_top r) (c := (1 : ℝ)),
          Lp.coeFn_add
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.2.1, r.1.2.2.2))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ) -
              indicatorConstLp 2 (measurableSet_sheetRect (r.1.1, r.1.2.2.2))
                (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ) -
              indicatorConstLp 2 (measurableSet_sheetRect (r.1.2.1, r.1.2.2.1))
                (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ))
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.1, r.1.2.2.1))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ)),
          Lp.coeFn_sub
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.2.1, r.1.2.2.2))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ) -
              indicatorConstLp 2 (measurableSet_sheetRect (r.1.1, r.1.2.2.2))
                (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ))
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.2.1, r.1.2.2.1))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ)),
          Lp.coeFn_sub
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.2.1, r.1.2.2.2))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ))
            (indicatorConstLp 2 (measurableSet_sheetRect (r.1.1, r.1.2.2.2))
              (posQuadMeasure_sheetRect_ne_top _) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect (r.1.2.1, r.1.2.2.2))
            (hμs := posQuadMeasure_sheetRect_ne_top _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect (r.1.1, r.1.2.2.2))
            (hμs := posQuadMeasure_sheetRect_ne_top _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect (r.1.2.1, r.1.2.2.1))
            (hμs := posQuadMeasure_sheetRect_ne_top _) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect (r.1.1, r.1.2.2.1))
            (hμs := posQuadMeasure_sheetRect_ne_top _) (c := (1 : ℝ))]
          with p hpr hadd hsub1 hsub2 hp1 hp2 hp3 hp4
        rw [hpr, hadd, Pi.add_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hp1, hp2, hp3, hp4]
        by_cases ha : p.1 ∈ Ioc (r.1.1 : ℝ) r.1.2.1 <;>
          by_cases hc : p.2 ∈ Ioc (r.1.2.2.1 : ℝ) r.1.2.2.2 <;>
          by_cases h10 : p.1 ∈ Ioc (0 : ℝ) r.1.2.1 <;>
          by_cases h11 : p.1 ∈ Ioc (0 : ℝ) r.1.1 <;>
          by_cases h20 : p.2 ∈ Ioc (0 : ℝ) r.1.2.2.2 <;>
          by_cases h21 : p.2 ∈ Ioc (0 : ℝ) r.1.2.2.1 <;>
          simp_all only [mem_rectSet, mem_sheetRect, mem_Ioc, indicator_of_mem,
            indicator_of_notMem, and_self, and_true, true_and, and_false, false_and,
            not_false_eq_true] <;>
          linarith [NNReal.coe_nonneg r.1.1, NNReal.coe_nonneg r.1.2.2.1,
            NNReal.coe_le_coe.mpr r.2.1, NNReal.coe_le_coe.mpr r.2.2]
      have hL1 := obsWienerLI_apply_sheetRectIndicatorLp hN coeff
        (w := (r.1.2.1, r.1.2.2.2)) ⟨h1Z, h2Z⟩
      have hL2 := obsWienerLI_apply_sheetRectIndicatorLp hN coeff
        (w := (r.1.1, r.1.2.2.2)) ⟨r.2.1.trans h1Z, h2Z⟩
      have hL3 := obsWienerLI_apply_sheetRectIndicatorLp hN coeff
        (w := (r.1.2.1, r.1.2.2.1)) ⟨h1Z, r.2.2.trans h2Z⟩
      have hL4 := obsWienerLI_apply_sheetRectIndicatorLp hN coeff
        (w := (r.1.1, r.1.2.2.1)) ⟨r.2.1.trans h1Z, r.2.2.trans h2Z⟩
      rw [hdec, map_add, map_sub, map_sub]
      dsimp only [L]
      rw [hL1, hL2, hL3, hL4]
      have hgen (w : ℝ≥0 × ℝ≥0) (hw : w ≤ Z) : obsL2 hN coeff w ∈ obsSpanSubmodule hN coeff Z := by
        rw [obsSpanSubmodule_def, closedAffineSpan_def]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr ⟨⟨w, hw⟩,
            Eventually.of_forall fun ω ↦ (obsProc_apply hN coeff w ω).symm⟩))
      have hconst : Lp.const 2 P coeff.U₀ ∈ obsSpanSubmodule hN coeff Z := by
        rw [obsSpanSubmodule_def]
        exact const_mem_closedAffineSpan _ coeff.U₀
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (hgen _ ⟨h1Z, h2Z⟩) hconst)
        (Submodule.sub_mem _ (hgen _ ⟨r.2.1.trans h1Z, h2Z⟩) hconst))
        (Submodule.sub_mem _ (hgen _ ⟨h1Z, r.2.2.trans h2Z⟩) hconst))
        (Submodule.sub_mem _ (hgen _ ⟨r.2.1.trans h1Z, r.2.2.trans h2Z⟩) hconst)
  have hsub : sheetRectLpSubmodule Z ≤ K := by
    rw [sheetRectLpSubmodule_eq_topologicalClosure Z]
    exact Submodule.topologicalClosure_minimal _ hspan hK_closed
  exact hsub hφ

theorem obsWienerInt_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0)
    (f : ℝ × ℝ → ℝ) :
    obsWienerInt hN coeff Z f ∈ obsSpanSubmodule hN coeff Z :=
  obsWienerLI_mem_obsSpanSubmodule hN coeff Z (sheetRectFuncLp_mem_sheetRectLpSubmodule Z f)

private lemma coercivity_const_add_obsWienerLI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (c₀ : ℝ) (φ : Lp ℝ 2 posQuadMeasure), φ ∈ sheetRectLpSubmodule Z →
      c * max |c₀| ‖φ‖ ≤
        ‖c₀ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) +
          obsWienerLI hN coeff Z φ‖ := by
  have := hN.isProbabilityMeasure
  obtain ⟨δ, hδ0, hδ⟩ := coeff.D_bounded_below
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨_, _, hD⟩ := coeff.exists_nonneg_bound_D
  let M := ‖obsWienerLI hN coeff Z‖
  have hM0 : 0 ≤ M := norm_nonneg _
  let Kmax := max (1 / δ) (1 + M / δ)
  have hKpos : 0 < Kmax := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Kmax⁻¹, inv_pos.mpr hKpos, fun c₀ φ hφ ↦ ?_⟩
  let V₁ : Lp ℝ 2 P := c₀ • Lp.const 2 P (1 : ℝ) +
    ∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure
  let V₂ : Lp ℝ 2 P := sheetWienerInt hN.sheet₂ Z
    (fun p ↦ (φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p))
  have hV₁_mem : V₁ ∈ closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P := by
    refine Submodule.add_mem _
      (Submodule.smul_mem _ c₀ (const_mem_closedAffineSpan _ 1)) ?_
    exact bochnerIntegral_mem_closedSubmodule (isClosed_closedAffineSpan _ P)
      (integrableOn_obsDrift coeff.measurable_G hG (continuous_signalL2 hN coeff) Z φ)
      (ae_of_all _ fun p ↦ Submodule.smul_mem _ _ (signalL2_mem_closedAffineSpan_signal hN coeff _))
  have hV₂_mem : V₂ ∈ closedLinearSpanOfLp hN.sheet₂.toL2 :=
    sheetWienerInt_mem_closedLinearSpan hN.sheet₂ Z _
  have horth : ⟪V₁, V₂⟫_ℝ = 0 :=
    (indepFun_sheetWiener_of_indep hN hV₁_mem hV₂_mem).1
  have hsum_eq : c₀ • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff Z φ = V₁ + V₂ := by
    rw [obsWienerLI_apply]
    dsimp only [V₁, V₂]
    abel
  have hpyth : ‖V₁ + V₂‖ ^ 2 = ‖V₁‖ ^ 2 + ‖V₂‖ ^ 2 := by
    simp_rw [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero V₁ V₂ horth
  have hV₂_lb : δ * ‖φ‖ ≤ ‖V₂‖ := by
    have hm := memLp_sheetRect_mul_coeff coeff.measurable_D hD Z φ
    have hsq : (δ * ‖φ‖) ^ 2 ≤ ‖V₂‖ ^ 2 := by
      rw [mul_pow, norm_sheetWienerInt_sq hN.sheet₂ hm]
      have hφ_sq : ‖φ‖ ^ 2 = ∫ p in sheetRect Z, ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure := by
        have hinner_sq : ‖φ‖ ^ 2 = ∫ p, ((φ : ℝ × ℝ → ℝ) p) ^ 2 ∂posQuadMeasure := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          rw [RCLike.inner_apply, conj_trivial, sq]
        rw [hinner_sq, ← integral_indicator (measurableSet_sheetRect Z)]
        refine integral_congr_ae ?_
        rw [mem_sheetRectLpSubmodule] at hφ
        filter_upwards [hφ] with p hp0
        by_cases hp : p ∈ sheetRect Z
        · simp [hp]
        · simp [hp, hp0 hp]
      rw [hφ_sq, ← integral_const_mul]
      have hint_rhs : Integrable (fun p ↦ ((φ : ℝ × ℝ → ℝ) p * coeff.D (toNNPair p)) ^ 2)
          (posQuadMeasure.restrict (sheetRect Z)) := by
        refine (hm.integrable_sq.mono_measure Measure.restrict_le_self).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_sheetRect Z)] with p hp
        simp [indicator_of_mem hp]
      have hint_lhs : Integrable (fun p ↦ δ ^ 2 * ((φ : ℝ × ℝ → ℝ) p) ^ 2)
          (posQuadMeasure.restrict (sheetRect Z)) :=
        ((Lp.memLp φ).integrable_sq.mono_measure Measure.restrict_le_self).const_mul _
      refine integral_mono_ae hint_lhs hint_rhs (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [mul_pow, mul_comm (δ ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by simpa [abs_of_nonneg hδ0.le] using hδ (toNNPair p))) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hφ_bd : ‖φ‖ ≤ (1 / δ) * ‖V₁ + V₂‖ := by
    have hV₂_sq : ‖V₂‖ ^ 2 ≤ ‖V₁ + V₂‖ ^ 2 := by
      rw [hpyth]
      exact le_add_of_nonneg_left (sq_nonneg ‖V₁‖)
    have hV₂_le : ‖V₂‖ ≤ ‖V₁ + V₂‖ := le_of_sq_le_sq hV₂_sq (norm_nonneg _)
    rw [one_div_mul_eq_div, le_div_iff₀ hδ0]
    exact (mul_comm ‖φ‖ δ ▸ hV₂_lb).trans hV₂_le
  have hc₀_bd : |c₀| ≤ (1 + M / δ) * ‖V₁ + V₂‖ := by
    have h1 : |c₀| = ‖c₀ • Lp.const 2 P (1 : ℝ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, lp_const_one_norm, mul_one]
    have htri : ‖c₀ • Lp.const 2 P (1 : ℝ)‖ ≤
        ‖V₁ + V₂‖ + ‖obsWienerLI hN coeff Z φ‖ := by
      have hsub : c₀ • Lp.const 2 P (1 : ℝ) = (V₁ + V₂) - obsWienerLI hN coeff Z φ := by
        rw [← hsum_eq, add_sub_cancel_right]
      rw [hsub]
      exact norm_sub_le _ _
    have hMφ : ‖obsWienerLI hN coeff Z φ‖ ≤ M * ‖φ‖ :=
      (obsWienerLI hN coeff Z).le_opNorm φ
    calc |c₀| ≤ ‖V₁ + V₂‖ + M * ‖φ‖ := h1 ▸ htri.trans (add_le_add le_rfl hMφ)
      _ ≤ ‖V₁ + V₂‖ + M * ((1 / δ) * ‖V₁ + V₂‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ_bd hM0)
      _ = (1 + M / δ) * ‖V₁ + V₂‖ := by ring
  rw [hsum_eq, inv_mul_le_iff₀ hKpos]
  exact max_le (hc₀_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    (hφ_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

private noncomputable def obsSpanMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    (ℝ × sheetRectLpSubmodule Z) →L[ℝ] Lp ℝ 2 P :=
  let _ := hN.isProbabilityMeasure
  { toFun x := x.1 • Lp.const 2 P (1 : ℝ) + obsWienerLI hN coeff Z x.2.1
    map_add' x y := by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, map_add]
      abel
    map_smul' c x := by
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_eq_mul,
        RingHom.id_apply, smul_add, smul_smul, map_smul]
    cont :=
      (continuous_fst.smul continuous_const).add
        ((obsWienerLI hN coeff Z).continuous.comp (continuous_subtype_val.comp continuous_snd)) }

private lemma obsSpanMap_eq_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    LinearMap.range (obsSpanMap hN coeff Z).toLinearMap = obsSpanSubmodule hN coeff Z := by
  have := hN.isProbabilityMeasure
  obtain ⟨c, hc0, hcoerc⟩ := coercivity_const_add_obsWienerLI hN coeff Z
  let T := obsSpanMap hN coeff Z
  have hT_closed : IsClosed (LinearMap.range T.toLinearMap : Set (Lp ℝ 2 P)) := by
    have : CompleteSpace (sheetRectLpSubmodule Z) :=
      (isClosed_sheetRectLpSubmodule Z).isComplete.completeSpace_coe
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hy_mem hy_tend
    choose xseq hxseq using hy_mem
    have hca : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN_ca⟩ := Metric.cauchySeq_iff.mp hy_tend.cauchySeq (c * ε) (mul_pos hc0 hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsub : ‖T (xseq m) - T (xseq n)‖ < c * ε := by
        have hm_eq : T (xseq m) = yseq m := hxseq m
        have hn_eq : T (xseq n) = yseq n := hxseq n
        rw [hm_eq, hn_eq, ← dist_eq_norm]
        exact hN_ca m hm n hn
      have hlb := hcoerc (xseq m - xseq n).1 (xseq m - xseq n).2.1
        ((sheetRectLpSubmodule Z).sub_mem (xseq m).2.2 (xseq n).2.2)
      have hTeq : (xseq m - xseq n).1 • Lp.const 2 P (1 : ℝ) +
          obsWienerLI hN coeff Z (xseq m - xseq n).2.1 = T (xseq m) - T (xseq n) := by
        change T (xseq m - xseq n) = T (xseq m) - T (xseq n)
        exact map_sub T _ _
      have hnorm_x : dist (xseq m) (xseq n) =
          max |(xseq m - xseq n).1| ‖(xseq m - xseq n).2.1‖ := by
        rw [dist_eq_norm]; rfl
      rw [hTeq] at hlb
      rw [hnorm_x]
      nlinarith
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hca
    have hcomp_eq : (⇑T ∘ xseq) = yseq := funext fun n ↦ hxseq n
    exact ⟨x, tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hx)
      (hcomp_eq ▸ hy_tend)⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨c₀, ⟨φ, hφ⟩⟩, rfl⟩
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₀ ?_)
      (obsWienerLI_mem_obsSpanSubmodule hN coeff Z hφ)
    rw [obsSpanSubmodule_def]
    exact const_mem_closedAffineSpan _ 1
  · rw [obsSpanSubmodule_def, closedAffineSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hT_closed
    rintro f (hf | ⟨⟨w, hw⟩, hfw⟩)
    · have h1 : f = Lp.const 2 P (1 : ℝ) :=
        Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
      rw [h1]
      exact ⟨(1, 0), by simp [obsSpanMap]⟩
    · have hobs : f = obsL2 hN coeff w :=
        Lp.ext (hfw.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff w ω))
      have hw_mem : sheetRectIndicatorLp w ∈ sheetRectLpSubmodule Z := by
        rw [mem_sheetRectLpSubmodule, sheetRectIndicatorLp_def]
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_sheetRect w)
          (hμs := posQuadMeasure_sheetRect_ne_top w) (c := (1 : ℝ))] with p hp hnot
        rw [hp, indicator_of_notMem fun h ↦ hnot (sheetRect_mono hw h)]
      refine ⟨(coeff.U₀, ⟨sheetRectIndicatorLp w, hw_mem⟩), ?_⟩
      change coeff.U₀ • Lp.const 2 P (1 : ℝ) +
          obsWienerLI hN coeff Z (sheetRectIndicatorLp w) = f
      have hsmul : coeff.U₀ • Lp.const 2 P (1 : ℝ) = Lp.const 2 P coeff.U₀ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul coeff.U₀ (Lp.const 2 P (1 : ℝ)),
          Lp.coeFn_const 2 P (1 : ℝ), Lp.coeFn_const 2 P coeff.U₀] with ω h1 h2 h3
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Function.const_apply, Function.const_apply,
          mul_one]
      rw [obsWienerLI_apply_sheetRectIndicatorLp hN coeff hw, hsmul, add_sub_cancel, hobs]

/-- §4 Span Lemma (`main.tex:358-363`): `obsSpanSubmodule hN coeff Z` coincides with the set of
elements `c₀ • 1 + ∫_0^Z f(ζ) U(dζ)` with `c₀ : ℝ` and `f ∈ L²((0, Z], posQuadMeasure)`. -/
theorem mem_obsSpanSubmodule_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) (W : Lp ℝ 2 P) :
    W ∈ obsSpanSubmodule hN coeff Z ↔
      ∃ (c₀ : ℝ) (f : ℝ × ℝ → ℝ),
        MemLp ((sheetRect Z).indicator f) 2 posQuadMeasure ∧
          W = c₀ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) +
            obsWienerInt hN coeff Z f := by
  rw [← obsSpanMap_eq_obsSpanSubmodule hN coeff Z, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨c₀, ⟨φ, hφ⟩⟩, rfl⟩
    refine ⟨c₀, (φ : ℝ × ℝ → ℝ),
      (Lp.memLp φ).indicator (measurableSet_sheetRect Z).nullMeasurableSet, ?_⟩
    change c₀ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) +
        obsWienerLI hN coeff Z φ =
      c₀ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) +
        obsWienerInt hN coeff Z (φ : ℝ × ℝ → ℝ)
    rw [obsWienerInt_def, sheetRectFuncLp_coe_eq_self hφ]
  · rintro ⟨c₀, f, _, rfl⟩
    exact ⟨(c₀, ⟨sheetRectFuncLp Z f, sheetRectFuncLp_mem_sheetRectLpSubmodule Z f⟩), rfl⟩

/-- Uniqueness of `(c₀, sheetRectFuncLp Z f)` in `c₀ • 1 + obsWienerInt hN coeff Z f`. -/
theorem obsWienerInt_const_add_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0)
    {c₁ c₂ : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ} :
    c₁ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) + obsWienerInt hN coeff Z f₁ =
      c₂ • (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) + obsWienerInt hN coeff Z f₂ ↔
      c₁ = c₂ ∧ sheetRectFuncLp Z f₁ = sheetRectFuncLp Z f₂ := by
  have := hN.isProbabilityMeasure
  constructor
  · intro heq
    obtain ⟨c, hc0, hcoerc⟩ := coercivity_const_add_obsWienerLI hN coeff Z
    have hdiff : (c₁ - c₂) • Lp.const 2 P (1 : ℝ) +
        obsWienerLI hN coeff Z (sheetRectFuncLp Z f₁ - sheetRectFuncLp Z f₂) = 0 := by
      rw [sub_smul, map_sub, ← obsWienerInt_def, ← obsWienerInt_def]
      calc (c₁ • Lp.const 2 P (1 : ℝ) - c₂ • Lp.const 2 P (1 : ℝ)) +
            (obsWienerInt hN coeff Z f₁ - obsWienerInt hN coeff Z f₂)
          = (c₁ • Lp.const 2 P (1 : ℝ) + obsWienerInt hN coeff Z f₁) -
            (c₂ • Lp.const 2 P (1 : ℝ) + obsWienerInt hN coeff Z f₂) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hmem := (sheetRectLpSubmodule Z).sub_mem
      (sheetRectFuncLp_mem_sheetRectLpSubmodule Z f₁)
      (sheetRectFuncLp_mem_sheetRectLpSubmodule Z f₂)
    have hle := hcoerc (c₁ - c₂) (sheetRectFuncLp Z f₁ - sheetRectFuncLp Z f₂) hmem
    rw [hdiff, norm_zero] at hle
    have hmax0 : max |c₁ - c₂| ‖sheetRectFuncLp Z f₁ - sheetRectFuncLp Z f₂‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hc0) (le_max_of_le_left (abs_nonneg _))
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq hmax0)
        (abs_nonneg _))),
      sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_right _ _).trans_eq hmax0))⟩
  · rintro ⟨rfl, hφ⟩
    rw [obsWienerInt_def, obsWienerInt_def, hφ]

end ObservationSpan

end Papers.arxiv_2407_06386

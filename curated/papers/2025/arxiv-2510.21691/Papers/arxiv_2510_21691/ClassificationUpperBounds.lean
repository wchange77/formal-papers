module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21691.EquivariantErrorBounds

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Classification Calibration Upper Bounds and Symmetry Dissent Tightening

This module formalizes the general and continuous classification calibration upper bounds of
Sections 4.1–4.2 of Edward Berman, Jacob Ginesin, Marco Pacini, and Robin Walters,
*On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21691».ece_nonneg`, `Papers.«arxiv-2510.21691».abs_fiberAcc_sub_le_one`,
  `Papers.«arxiv-2510.21691».ece_le_one`,
  `Papers.«arxiv-2510.21691».tendsto_binCondAcc_of_continuousAt`,
  `Papers.«arxiv-2510.21691».tendsto_binnedECE_eq_ece`,
  `Papers.«arxiv-2510.21691».ece_le_half_add_integral_abs_sub_half`: `[0, 1]` bounds on expected
  calibration error, symmetric-bin conditional accuracy and ECE limit, and unconstrained ECE
  upper bound.
* `Papers.«arxiv-2510.21691».integrable_fiberAcc_of_aestronglyMeasurable`,
  `Papers.«arxiv-2510.21691».measurable_majorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».measurable_minorityOrbitDissent`: integrability of fiberwise
  accuracy and measurability of majority and minority orbit dissent functionals.
* `Papers.«arxiv-2510.21691».integral_abs_fiberAcc_sub_half_eq`,
  `Papers.«arxiv-2510.21691».ece_le_fiber_majorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».ece_le_integral_fiber_majorityOrbitDissent`,
  `Papers.«arxiv-2510.21691».ece_le_min_fiber_dissent`,
  `Papers.«arxiv-2510.21691».ece_le_min_fiber_majorityOrbitDissent`: fiberwise partition
  identity, sharp fiberwise invariant ECE upper bounds, and minimum-fiber-dissent bounds.
* `Papers.«arxiv-2510.21691».accCls_withDensity_bounds_of_card_two`,
  `Papers.«arxiv-2510.21691».ece_le_one_sub_min_fiber_dissent_of_card_two`,
  `Papers.«arxiv-2510.21691».ece_le_rescaled_orbitDissent`: two-sided binary classification
  accuracy bounds, unconditional `1 - m` ECE bound for binary classification, and rescaled
  continuous orbit-dissent ECE upper bound.

## Source correspondence

* Section 4.1 (`sec:class_bounds`, `eq:ECE`, `eq:well_def`, `main.tex:363-383`):
  `tendsto_binCondAcc_of_continuousAt`, `tendsto_binnedECE_eq_ece`.
* Section 4.2, `[0, 1]` bounds and Proposition 1 `prop:naive` (`main.tex:384-394`):
  `ece_nonneg`, `abs_fiberAcc_sub_le_one`, `ece_le_one`,
  `ece_le_half_add_integral_abs_sub_half`.
* Section 4.2, Theorem 1 `thm:inc_bound` and `eq:first_int`–`eq:second_int` (`main.tex:405-453`):
  `integral_abs_fiberAcc_sub_half_eq`, `ece_le_fiber_majorityOrbitDissent`,
  `ece_le_integral_fiber_majorityOrbitDissent`, `ece_le_rescaled_orbitDissent`.
* Section 4.2, Corollary 1 `cor:special_m` (`main.tex:459-465`):
  `ece_le_min_fiber_dissent`, `ece_le_min_fiber_majorityOrbitDissent`.
* Section 4.2, Corollary 2 `cor:binary_cor` (`main.tex:475-480`):
  `accCls_withDensity_bounds_of_card_two`, `ece_le_one_sub_min_fiber_dissent_of_card_two`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Basic ECE bounds and symmetric-bin limit -/

section BasicECE

/-- Expected calibration error is nonnegative for all measures `μP` and fiber kernels `κ`. -/
theorem ece_nonneg {X Y : Type*} [MeasurableSpace X]
    (μP : Measure ℝ) (κ : ℝ → Measure X) (f : X → Y) (h : X → Y × ℝ) :
    0 ≤ ece μP κ f h := by
  rw [ece_def]
  exact integral_nonneg fun p ↦ abs_nonneg _

/-- On any confidence value `p ∈ [0, 1]` whose fiber measure `κ p` is a probability measure,
`|fiberAcc κ f hY p - p| ≤ 1`. -/
theorem abs_fiberAcc_sub_le_one {X Y : Type*} [MeasurableSpace X]
    (κ : ℝ → Measure X) (f hY : X → Y) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (κ p)] :
    |fiberAcc κ f hY p - p| ≤ 1 := by
  have h0 : 0 ≤ fiberAcc κ f hY p := by
    rw [fiberAcc_def]
    exact accCls_nonneg (κ p) f hY
  have h1 : fiberAcc κ f hY p ≤ 1 := by
    rw [fiberAcc_def]
    exact accCls_le_one (κ p) f hY
  exact abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- When `μP` is a probability measure supported on `[0, 1]` and `κ p` is `μP`-almost everywhere
a probability measure, the expected calibration error satisfies `ece μP κ f h ≤ 1`. -/
theorem ece_le_one {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] (hsupp : μP (Icc (0 : ℝ) 1)ᶜ = 0)
    {κ : ℝ → Measure X} (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    (f : X → Y) (h : X → Y × ℝ) :
    ece μP κ f h ≤ 1 := by
  rw [ece_def]
  by_cases hint : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP
  · have hae : ∀ᵐ p ∂μP, |fiberAcc κ f (Prod.fst ∘ h) p - p| ≤ 1 := by
      filter_upwards [mem_ae_iff.mpr hsupp, hprob] with p hp hκp
      exact @abs_fiberAcc_sub_le_one _ _ _ κ f (Prod.fst ∘ h) p hp hκp
    calc ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂μP := integral_mono_ae hint (integrable_const 1) hae
      _ = 1 := by simp
  · rw [integral_undef hint]
    exact zero_le_one

/-- Symmetric-bin conditional accuracy limit: if a confidence density `r` and conditional
accuracy function `a` are strongly measurable and continuous at `p` with `0 < r p`, then the
ratio `(∫ u in Ioo (p - ε) (p + ε), r u * a u) / (∫ u in Ioo (p - ε) (p + ε), r u)` converges to
`a p` as `ε → 0⁺`. -/
theorem tendsto_binCondAcc_of_continuousAt
    {r a : ℝ → ℝ} {p : ℝ}
    (hr_meas : AEStronglyMeasurable r volume) (ha_meas : AEStronglyMeasurable a volume)
    (hr_cont : ContinuousAt r p) (ha_cont : ContinuousAt a p) (hr_pos : 0 < r p) :
    Tendsto (fun ε : ℝ ↦
        (∫ u in Ioo (p - ε) (p + ε), r u * a u) / (∫ u in Ioo (p - ε) (p + ε), r u))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (a p)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.1 hr_cont (r p / 2) (half_pos hr_pos)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.1 ha_cont (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη₁_pos hη₂_pos)] with ε ⟨hε_pos, hε_lt⟩
  have hε₁ : ε < η₁ := hε_lt.trans_le (min_le_left _ _)
  have hε₂ : ε < η₂ := hε_lt.trans_le (min_le_right _ _)
  set S : Set ℝ := Ioo (p - ε) (p + ε)
  have hS_fin : volume S < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hS_dist : ∀ u ∈ S, dist u p < ε := fun u ⟨hu1, hu2⟩ ↦ by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hr_bounds : ∀ u ∈ S, r p / 2 ≤ r u ∧ ‖r u‖ ≤ 2 * r p := fun u hu ↦ by
    have hru := hη₁ (hS_dist u hu |>.trans hε₁)
    rw [Real.dist_eq, abs_lt] at hru
    have hnn : 0 ≤ r u := by linarith
    refine ⟨by linarith, ?_⟩
    rw [Real.norm_of_nonneg hnn]
    linarith
  have ha_bounds : ∀ u ∈ S, |a u - a p| ≤ δ / 2 ∧ ‖a u‖ ≤ ‖a p‖ + δ / 2 := fun u hu ↦ by
    have hau := (hη₂ (hS_dist u hu |>.trans hε₂)).le
    rw [Real.dist_eq] at hau
    refine ⟨hau, ?_⟩
    calc ‖a u‖ = ‖(a u - a p) + a p‖ := by ring_nf
      _ ≤ ‖a u - a p‖ + ‖a p‖ := norm_add_le _ _
      _ ≤ δ / 2 + ‖a p‖ := by rw [Real.norm_eq_abs]; linarith
      _ = ‖a p‖ + δ / 2 := add_comm _ _
  have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) S volume := fun c ↦ by
    rw [IntegrableOn]
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
    exact integrable_const c
  have hr_int : IntegrableOn r S volume := by
    refine (hconst_int (2 * r p)).mono' hr_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hr_bounds u hu).2
  have hra_int : IntegrableOn (fun u ↦ r u * a u) S volume := by
    refine (hconst_int ((2 * r p) * (‖a p‖ + δ / 2))).mono' (hr_meas.mul ha_meas).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul]
    exact mul_le_mul (hr_bounds u hu).2 (ha_bounds u hu).2 (norm_nonneg _) (by linarith)
  have hD_pos : 0 < ∫ u in S, r u := by
    have hle : ∫ _ in S, (r p / 2) ≤ ∫ u in S, r u := by
      refine setIntegral_mono_on (hconst_int (r p / 2)) hr_int measurableSet_Ioo fun u hu ↦ ?_
      exact (hr_bounds u hu).1
    have hval : ∫ _ in S, (r p / 2) = ε * r p := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    nlinarith
  have hdiff_eq : (∫ u in S, r u * a u) / (∫ u in S, r u) - a p =
      (∫ u in S, r u * (a u - a p)) / (∫ u in S, r u) := by
    rw [div_sub' hD_pos.ne']
    congr 1
    have hrap : IntegrableOn (fun u ↦ r u * a p) S volume := hr_int.mul_const (a p)
    have hsub : (fun u ↦ r u * (a u - a p)) = fun u ↦ r u * a u - r u * a p := by
      ext u; ring
    rw [hsub, integral_sub hra_int hrap, integral_mul_const]
  rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hD_pos]
  have hnum_le : |∫ u in S, r u * (a u - a p)| ≤ (∫ u in S, r u) * (δ / 2) := by
    have hsub_int : IntegrableOn (fun u ↦ r u * (a u - a p)) S volume := by
      have : (fun u ↦ r u * (a u - a p)) = fun u ↦ r u * a u - r u * a p := by ext u; ring
      rw [this]
      exact hra_int.sub (hr_int.mul_const (a p))
    calc |∫ u in S, r u * (a u - a p)|
        = ‖∫ u in S, r u * (a u - a p)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in S, ‖r u * (a u - a p)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in S, r u * (δ / 2) := by
          refine setIntegral_mono_on hsub_int.norm (hr_int.mul_const (δ / 2))
            measurableSet_Ioo fun u hu ↦ ?_
          have hr_nn : 0 ≤ r u := by linarith [(hr_bounds u hu).1]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr_nn]
          exact mul_le_mul_of_nonneg_left (ha_bounds u hu).1 hr_nn
      _ = (∫ u in S, r u) * (δ / 2) := integral_mul_const _ _
  calc |∫ u in S, r u * (a u - a p)| / (∫ u in S, r u)
      ≤ ((∫ u in S, r u) * (δ / 2)) / (∫ u in S, r u) :=
        div_le_div_of_nonneg_right hnum_le hD_pos.le
    _ = δ / 2 := mul_div_cancel_left₀ (δ / 2) hD_pos.ne'
    _ < δ := half_lt_self hδ

/-- Dominated convergence for binned expected calibration error: if `binAcc ε p` lies in `[0, 1]`
and converges `μP`-almost everywhere to `fiberAcc κ f (Prod.fst ∘ h) p` as `ε → 0⁺`, then
`∫ p, |binAcc ε p - p| ∂μP` converges to `ece μP κ f h`. -/
theorem tendsto_binnedECE_eq_ece {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsFiniteMeasure μP] {κ : ℝ → Measure X} {f : X → Y} {h : X → Y × ℝ}
    {binAcc : ℝ → ℝ → ℝ}
    (hmeas : ∀ ε > 0, AEStronglyMeasurable (binAcc ε) μP)
    (hbdd : ∀ ε > 0, ∀ᵐ p ∂μP, 0 ≤ binAcc ε p ∧ binAcc ε p ≤ 1)
    (hid : Integrable (id : ℝ → ℝ) μP)
    (htend : ∀ᵐ p ∂μP,
      Tendsto (fun ε ↦ binAcc ε p) (nhdsWithin 0 (Ioi 0))
        (𝓝 (fiberAcc κ f (Prod.fst ∘ h) p))) :
    Tendsto (fun ε ↦ ∫ p, |binAcc ε p - p| ∂μP)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (ece μP κ f h)) := by
  rw [ece_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ 1 + ‖p‖) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((hmeas ε hε).sub hid.aestronglyMeasurable).norm
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [hbdd ε hε] with p ⟨hp0, hp1⟩
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    calc |binAcc ε p - p| ≤ |binAcc ε p| + |p| := abs_sub _ _
      _ = binAcc ε p + |p| := by rw [abs_of_nonneg hp0]
      _ ≤ 1 + |p| := by linarith
  · exact (integrable_const 1).add hid.norm
  · filter_upwards [htend] with p hp
    exact (hp.sub tendsto_const_nhds).abs

/-- Without any symmetry or invariance assumption on `h`, if `μP` is a probability measure and
`κ p` is `μP`-almost everywhere a probability measure, then
`ece μP κ f h ≤ 1 / 2 + ∫ p, |1 / 2 - p| ∂μP`. -/
theorem ece_le_half_add_integral_abs_sub_half {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsProbabilityMeasure μP]
    {κ : ℝ → Measure X} (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP)
    (f : X → Y) (h : X → Y × ℝ) :
    ece μP κ f h ≤ 1 / 2 + ∫ p, |1 / 2 - p| ∂μP := by
  rw [ece_def]
  by_cases hint : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP
  · have hrhs_int : Integrable (fun p : ℝ ↦ (1 / 2 : ℝ) + |1 / 2 - p|) μP :=
      (integrable_const (1 / 2 : ℝ)).add hid
    have hae : ∀ᵐ p ∂μP,
        |fiberAcc κ f (Prod.fst ∘ h) p - p| ≤ (1 / 2 : ℝ) + |1 / 2 - p| := by
      filter_upwards [hprob] with p hκp
      have h0 : 0 ≤ fiberAcc κ f (Prod.fst ∘ h) p := by
        rw [fiberAcc_def]; exact accCls_nonneg (κ p) f (Prod.fst ∘ h)
      have h1 : fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 := by
        rw [fiberAcc_def]; exact @accCls_le_one _ _ _ (κ p) hκp f (Prod.fst ∘ h)
      have habs_half : |fiberAcc κ f (Prod.fst ∘ h) p - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc |fiberAcc κ f (Prod.fst ∘ h) p - p|
          = |(fiberAcc κ f (Prod.fst ∘ h) p - 1 / 2) + (1 / 2 - p)| := by ring_nf
        _ ≤ |fiberAcc κ f (Prod.fst ∘ h) p - 1 / 2| + |1 / 2 - p| := abs_add_le _ _
        _ ≤ 1 / 2 + |1 / 2 - p| := by linarith
    calc ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP
        ≤ ∫ p, ((1 / 2 : ℝ) + |1 / 2 - p|) ∂μP := integral_mono_ae hint hrhs_int hae
      _ = (∫ _ : ℝ, (1 / 2 : ℝ) ∂μP) + ∫ p, |1 / 2 - p| ∂μP :=
          integral_add (integrable_const (1 / 2 : ℝ)) hid
      _ = 1 / 2 + ∫ p, |1 / 2 - p| ∂μP := by simp
  · rw [integral_undef hint]
    have hnn : 0 ≤ ∫ p : ℝ, |1 / 2 - p| ∂μP := integral_nonneg fun p ↦ abs_nonneg _
    linarith

end BasicECE

/-! ### Invariant ECE upper bounds and orbit-dissent measurability -/

section InvariantUpperBounds

/-- Whenever `μP` is a finite measure, `κ p` is `μP`-almost everywhere a probability measure,
and `fiberAcc κ f hY` is `μP`-almost everywhere strongly measurable, `fiberAcc κ f hY` is
integrable with respect to `μP`. -/
theorem integrable_fiberAcc_of_aestronglyMeasurable {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsFiniteMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p)) {f hY : X → Y}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f hY) μP) :
    Integrable (fiberAcc κ f hY) μP := by
  refine (integrable_const (1 : ℝ)).mono' hacc_meas ?_
  filter_upwards [hprob] with p hκp
  have h0 : 0 ≤ fiberAcc κ f hY p := by rw [fiberAcc_def]; exact accCls_nonneg (κ p) f hY
  have h1 : fiberAcc κ f hY p ≤ 1 := by
    rw [fiberAcc_def]; exact @accCls_le_one _ _ _ (κ p) hκp f hY
  rw [Real.norm_of_nonneg h0]
  exact h1

private theorem nullMeasurableSet_ge_half {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} {κ : ℝ → Measure X} {f hY : X → Y}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f hY) μP) :
    NullMeasurableSet {p : ℝ | 1 / 2 ≤ fiberAcc κ f hY p} μP :=
  hacc_meas.aemeasurable.nullMeasurable measurableSet_Ici

/-- Partition identity decomposing `∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - 1 / 2| ∂μP` across the
low-accuracy confidence region `{p | fiberAcc < 1 / 2}` and the high-accuracy confidence region
`{p | 1 / 2 ≤ fiberAcc}`. -/
theorem integral_abs_fiberAcc_sub_half_eq {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsFiniteMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p)) {f : X → Y} {h : X → Y × ℝ}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP) :
    ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - 1 / 2| ∂μP =
      (1 / 2 : ℝ) *
        (μP.real {p : ℝ | fiberAcc κ f (Prod.fst ∘ h) p < 1 / 2} -
          μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}) -
      (∫ p in {p : ℝ | fiberAcc κ f (Prod.fst ∘ h) p < 1 / 2},
        fiberAcc κ f (Prod.fst ∘ h) p ∂μP) +
      ∫ p in {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p},
        fiberAcc κ f (Prod.fst ∘ h) p ∂μP := by
  set a := fiberAcc κ f (Prod.fst ∘ h)
  set P₂ : Set ℝ := {p : ℝ | 1 / 2 ≤ a p}
  set P₁ : Set ℝ := {p : ℝ | a p < 1 / 2}
  have hP₁_compl : P₁ = P₂ᶜ := by ext p; simp [P₁, P₂]
  have hP₂_nm : NullMeasurableSet P₂ μP := nullMeasurableSet_ge_half hacc_meas
  have hP₁_nm : NullMeasurableSet P₁ μP := hP₁_compl ▸ hP₂_nm.compl
  have ha_int : Integrable a μP := integrable_fiberAcc_of_aestronglyMeasurable hprob hacc_meas
  have h1_int : IntegrableOn (fun p ↦ (1 / 2 : ℝ) - a p) P₁ μP :=
    ((integrable_const (1 / 2 : ℝ)).sub ha_int).integrableOn
  have h2_int : IntegrableOn (fun p ↦ a p - 1 / 2) P₂ μP :=
    (ha_int.sub (integrable_const (1 / 2 : ℝ))).integrableOn
  have hsplit : (fun p ↦ |a p - 1 / 2|) =
      fun p ↦ P₁.indicator (fun p ↦ (1 / 2 : ℝ) - a p) p +
        P₂.indicator (fun p ↦ a p - 1 / 2) p := by
    ext p
    by_cases hp : 1 / 2 ≤ a p
    · have hp1 : p ∉ P₁ := not_lt.2 hp
      have hp2 : p ∈ P₂ := hp
      rw [Set.indicator_of_notMem hp1, Set.indicator_of_mem hp2, zero_add,
        abs_of_nonneg (sub_nonneg.2 hp)]
    · push Not at hp
      have hp1 : p ∈ P₁ := hp
      have hp2 : p ∉ P₂ := not_le.2 hp
      rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hp2, add_zero,
        abs_of_neg (sub_neg.2 hp), neg_sub]
  rw [hsplit, integral_add (h1_int.integrable_indicator₀ hP₁_nm)
      (h2_int.integrable_indicator₀ hP₂_nm),
    integral_indicator₀ hP₁_nm, integral_indicator₀ hP₂_nm,
    integral_sub (integrable_const (1 / 2 : ℝ)).integrableOn ha_int.integrableOn,
    integral_sub ha_int.integrableOn (integrable_const (1 / 2 : ℝ)).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Fiberwise expected calibration error upper bound: if on `μP`-almost every high-accuracy fiber
`p ∈ P₂ = {p | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}` the conditional accuracy satisfies
`fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - dissent_p p`, then
`ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - ∫ p in P₂, dissent_p p ∂μP`. -/
theorem ece_le_fiber_majorityOrbitDissent {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {f : X → Y} {h : X → Y × ℝ}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP)
    {dissent_p : ℝ → ℝ}
    (hdiss_int : IntegrableOn dissent_p {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} μP)
    (hdiss_le : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p →
      fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - dissent_p p) :
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        ∫ p in {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}, dissent_p p ∂μP := by
  set a := fiberAcc κ f (Prod.fst ∘ h)
  set P₂ : Set ℝ := {p : ℝ | 1 / 2 ≤ a p}
  have hP₂_nm : NullMeasurableSet P₂ μP := nullMeasurableSet_ge_half hacc_meas
  have ha_int : Integrable a μP := integrable_fiberAcc_of_aestronglyMeasurable hprob hacc_meas
  have hp_int : Integrable (id : ℝ → ℝ) μP := by
    have : (id : ℝ → ℝ) = fun p ↦ (1 / 2 : ℝ) - ((1 / 2 : ℝ) - p) := by
      ext p; simp
    have hsub : AEStronglyMeasurable (fun p : ℝ ↦ (1 / 2 : ℝ) - p) μP :=
      measurable_const.sub measurable_id |>.aestronglyMeasurable
    have hsub_int : Integrable (fun p : ℝ ↦ (1 / 2 : ℝ) - p) μP :=
      hid.mono' hsub (ae_of_all _ fun p ↦ le_refl _)
    rw [this]
    exact (integrable_const (1 / 2 : ℝ)).sub hsub_int
  have hlhs_int : Integrable (fun p ↦ |a p - p|) μP :=
    (ha_int.sub hp_int).norm
  have hdiss_ind_int : Integrable (P₂.indicator dissent_p) μP :=
    hdiss_int.integrable_indicator₀ hP₂_nm
  have hrhs_int :
      Integrable (fun p ↦ ((1 / 2 : ℝ) + |1 / 2 - p|) - P₂.indicator dissent_p p) μP :=
    ((integrable_const (1 / 2 : ℝ)).add hid).sub hdiss_ind_int
  have hae :
      ∀ᵐ p ∂μP, |a p - p| ≤ ((1 / 2 : ℝ) + |1 / 2 - p|) - P₂.indicator dissent_p p := by
    filter_upwards [hdiss_le] with p hp_diss
    have h0 : 0 ≤ a p := by
      dsimp only [a]; rw [fiberAcc_def]; exact accCls_nonneg (κ p) f (Prod.fst ∘ h)
    have htri : |a p - p| ≤ |a p - 1 / 2| + |1 / 2 - p| := by
      calc |a p - p| = |(a p - 1 / 2) + (1 / 2 - p)| := by ring_nf
        _ ≤ |a p - 1 / 2| + |1 / 2 - p| := abs_add_le _ _
    by_cases hp : 1 / 2 ≤ a p
    · have hpP₂ : p ∈ P₂ := hp
      have hab : |a p - 1 / 2| ≤ 1 / 2 - dissent_p p := by
        rw [abs_of_nonneg (sub_nonneg.2 hp)]
        linarith [hp_diss hp]
      rw [Set.indicator_of_mem hpP₂]
      linarith
    · have hpP₂ : p ∉ P₂ := hp
      push Not at hp
      have hab : |a p - 1 / 2| ≤ 1 / 2 := by
        rw [abs_of_neg (sub_neg.2 hp)]
        linarith
      rw [Set.indicator_of_notMem hpP₂]
      linarith
  rw [ece_def]
  calc ∫ p, |a p - p| ∂μP
      ≤ ∫ p, (((1 / 2 : ℝ) + |1 / 2 - p|) - P₂.indicator dissent_p p) ∂μP :=
        integral_mono_ae hlhs_int hrhs_int hae
    _ = (∫ p, ((1 / 2 : ℝ) + |1 / 2 - p|) ∂μP) - ∫ p, P₂.indicator dissent_p p ∂μP :=
        integral_sub ((integrable_const (1 / 2 : ℝ)).add hid) hdiss_ind_int
    _ = 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - ∫ p in P₂, dissent_p p ∂μP := by
        rw [integral_add (integrable_const (1 / 2 : ℝ)) hid, integral_indicator₀ hP₂_nm]
        simp

/-- When `Prod.fst ∘ h` is `G`-invariant and each high-accuracy fiber
`κ p = (μFp p).withDensity (qp p)` carries an orbit decomposition, `ece μP κ f h` is bounded
above by subtracting the integrated fiberwise majority orbit dissent over the high-accuracy
region `{p | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}`. -/
theorem ece_le_integral_fiber_majorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {Fp : ℝ → Set X} {μFp νp : ℝ → Measure X} {μG : Measure G} [SFinite μG]
    {αp : ℝ → X → G → ℝ} {qp : ℝ → X → ℝ}
    {f : X → Y} (hf : Measurable f) {h : X → Y × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h)) (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP)
    (hfiber : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p →
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (qp p x)) ∧
        IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧
        Measurable (qp p) ∧ (∀ x, 0 ≤ qp p x) ∧ Integrable (qp p) (μFp p))
    (hdiss_int : IntegrableOn
      (fun p ↦ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p)
      {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} μP) :
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        ∫ p in {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p},
          (∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p) ∂μP := by
  have hdiag_eq : MeasurableSet {w : Y × Y | w.1 = w.2} := isOpen_discrete _ |>.measurableSet
  have hset_eq : MeasurableSet {z : X | f z = (Prod.fst ∘ h) z} :=
    hdiag_eq.preimage (hf.prodMk hhY_meas)
  refine ece_le_fiber_majorityOrbitDissent hprob hacc_meas hid hdiss_int ?_
  filter_upwards [hprob, hfiber] with p hκp hp hp_ge
  obtain ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int⟩ := hp hp_ge
  have herr_ge : ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p ≤
      errCls (κ p) f (Prod.fst ∘ h) := by
    rw [hκ_eq]
    exact @errCls_withDensity_ge_integral_majorityOrbitDissent G X Y _ _ _ _ _ _ _ _ _ _
      (Fp p) (μFp p) (νp p) μG _ (αp p) hdec (qp p) hqp_meas hqp_nn hqp_int f (Prod.fst ∘ h)
      hf hhY_meas hhY_inv
  have hsum : accCls (κ p) f (Prod.fst ∘ h) + errCls (κ p) f (Prod.fst ∘ h) = 1 :=
    @accCls_add_errCls _ _ _ (κ p) hκp f (Prod.fst ∘ h) hset_eq
  rw [fiberAcc_def]
  linarith

/-- If `fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - m` holds for `μP`-almost every `p` in the
high-accuracy confidence region `P₂ = {p | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}`, then
`ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - m * μP.real P₂`. -/
theorem ece_le_min_fiber_dissent {X Y : Type*} [MeasurableSpace X]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {f : X → Y} {h : X → Y × ℝ}
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP)
    {m : ℝ}
    (hm_le : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p →
      fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - m) :
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        m * μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} := by
  have h := ece_le_fiber_majorityOrbitDissent hprob hacc_meas hid
    (dissent_p := fun _ ↦ m) (integrable_const m).integrableOn hm_le
  simpa [setIntegral_const, smul_eq_mul, mul_comm m] using h

/-- If `m` uniformly lower-bounds the fiberwise integrated majority orbit dissent
`∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p` across the
high-accuracy region `P₂ = {p | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}`, then
`ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - m * μP.real P₂`. -/
theorem ece_le_min_fiber_majorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {Fp : ℝ → Set X} {μFp νp : ℝ → Measure X} {μG : Measure G} [SFinite μG]
    {αp : ℝ → X → G → ℝ} {qp : ℝ → X → ℝ}
    {f : X → Y} (hf : Measurable f) {h : X → Y × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h)) (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP) {m : ℝ}
    (hfiber : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p →
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (qp p x)) ∧
        IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧
        Measurable (qp p) ∧ (∀ x, 0 ≤ qp p x) ∧ Integrable (qp p) (μFp p) ∧
        m ≤ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p) :
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        m * μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} := by
  have hdiag_eq : MeasurableSet {w : Y × Y | w.1 = w.2} := isOpen_discrete _ |>.measurableSet
  have hset_eq : MeasurableSet {z : X | f z = (Prod.fst ∘ h) z} :=
    hdiag_eq.preimage (hf.prodMk hhY_meas)
  refine ece_le_min_fiber_dissent hprob hacc_meas hid ?_
  filter_upwards [hprob, hfiber] with p hκp hp hp_ge
  obtain ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int, hm_diss⟩ := hp hp_ge
  have herr_ge : ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p ≤
      errCls (κ p) f (Prod.fst ∘ h) := by
    rw [hκ_eq]
    exact @errCls_withDensity_ge_integral_majorityOrbitDissent G X Y _ _ _ _ _ _ _ _ _ _
      (Fp p) (μFp p) (νp p) μG _ (αp p) hdec (qp p) hqp_meas hqp_nn hqp_int f (Prod.fst ∘ h)
      hf hhY_meas hhY_inv
  have hsum : accCls (κ p) f (Prod.fst ∘ h) + errCls (κ p) f (Prod.fst ∘ h) = 1 :=
    @accCls_add_errCls _ _ _ (κ p) hκp f (Prod.fst ∘ h) hset_eq
  rw [fiberAcc_def]
  linarith

private theorem stronglyMeasurable_orbitDisagreement
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) {f : X → Y} (hf : Measurable f) (y : Y) :
    StronglyMeasurable fun x ↦
      ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
  have hy_set : MeasurableSet {w : X | f w ≠ y} :=
    hf ((isOpen_discrete ({y} : Set Y)).measurableSet.compl)
  have hrew : (fun x ↦ ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
      ∂orbitMeasure μG α x) =
      fun x ↦ ∫ g : G, q (g • x) * {w : X | f w ≠ y}.indicator (1 : X → ℝ) (g • x) *
        α x g ∂μG := by
    ext x
    have hm_y : Measurable fun z ↦ q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hy_set)
    exact integral_orbitMeasure_real (hdec.measurable_smul_left x)
      (hdec.measurable_weight_apply x) (hdec.weight_nonneg x) hm_y.aestronglyMeasurable
  rw [hrew]
  have hprod : Measurable fun p : G × X ↦
      q (p.1 • p.2) * {w : X | f w ≠ y}.indicator (1 : X → ℝ) (p.1 • p.2) * α p.2 p.1 :=
    (((hq_meas.mul (measurable_const.indicator hy_set)).comp hdec.measurable_smul).mul
      (hdec.measurable_weight.comp measurable_swap))
  exact hprod.stronglyMeasurable.integral_prod_left'

/-- Under an `SFinite` group reference measure `μG` and an orbit decomposition, the majority
label orbit dissent `majorityOrbitDissent (orbitMeasure μG α) q f` is measurable whenever `q` and
`f` are measurable. -/
theorem measurable_majorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) {f : X → Y} (hf : Measurable f) :
    Measurable (majorityOrbitDissent (orbitMeasure μG α) q f) := by
  classical
  have hall : ∀ s : Finset Y, ∀ hs : s.Nonempty, Measurable fun x ↦
      s.inf' hs fun y ↦
        ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    intro s
    refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
    intro c s _ ih _
    have hc := stronglyMeasurable_orbitDisagreement hdec hq_meas hf c
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hc.measurable
    · simp_rw [Finset.inf'_insert hne]
      exact hc.measurable.min (ih hne)
  rw [funext (majorityOrbitDissent_def (orbitMeasure μG α) q f)]
  exact hall Finset.univ Finset.univ_nonempty

/-- Under an `SFinite` group reference measure `μG` and an orbit decomposition, the minority
label orbit dissent `minorityOrbitDissent (orbitMeasure μG α) q f` is measurable whenever `q` and
`f` are measurable. -/
theorem measurable_minorityOrbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) {f : X → Y} (hf : Measurable f) :
    Measurable (minorityOrbitDissent (orbitMeasure μG α) q f) := by
  classical
  have hall : ∀ s : Finset Y, ∀ hs : s.Nonempty, Measurable fun x ↦
      s.sup' hs fun y ↦
        ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    intro s
    refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
    intro c s _ ih _
    have hc := stronglyMeasurable_orbitDisagreement hdec hq_meas hf c
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hc.measurable
    · simp_rw [Finset.sup'_insert hne]
      exact hc.measurable.max (ih hne)
  rw [funext (minorityOrbitDissent_def (orbitMeasure μG α) q f)]
  exact hall Finset.univ Finset.univ_nonempty

/-- Two-sided binary classification accuracy bounds on a probability space (`Fintype.card Y = 2`):
for any `G`-invariant classifier `hY : X → Y`, the classification accuracy simultaneously
satisfies `∫ x in F, majorityOrbitDissent (orbitMeasure μG α) q f x ∂ν ≤ accCls` and
`accCls ≤ 1 - ∫ x in F, majorityOrbitDissent (orbitMeasure μG α) q f x ∂ν`. -/
theorem accCls_withDensity_bounds_of_card_two
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Set X} {μX ν : Measure X} {μG : Measure G} [SFinite μG] {α : X → G → ℝ}
    (hdec : IsOrbitDecomposition G F μX ν μG α)
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μX)
    [hprob : IsProbabilityMeasure (μX.withDensity fun x ↦ ENNReal.ofReal (q x))]
    {f hY : X → Y} (hf : Measurable f) (hhY_meas : Measurable hY) (hhY_inv : IsInvariant G hY) :
    ∫ x in F, majorityOrbitDissent (orbitMeasure μG α) q f x ∂ν ≤
        accCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY ∧
      accCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY ≤
        1 - ∫ x in F, majorityOrbitDissent (orbitMeasure μG α) q f x ∂ν := by
  have hdiag_eq : MeasurableSet {w : Y × Y | w.1 = w.2} := isOpen_discrete _ |>.measurableSet
  have hset_eq : MeasurableSet {z : X | f z = hY z} := hdiag_eq.preimage (hf.prodMk hhY_meas)
  have hsum : accCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY +
      errCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY = 1 :=
    accCls_add_errCls _ hset_eq
  have herr_ge := errCls_withDensity_ge_integral_majorityOrbitDissent hdec
    hq_meas hq_nn hq_int hf hhY_meas hhY_inv
  refine ⟨?_, by linarith⟩
  have hmeas_orb : Measurable (orbitMeasure μG α) := hdec.measurable_orbitMeasure
  have hacc_eq : accCls (μX.withDensity fun x ↦ ENNReal.ofReal (q x)) f hY =
      ∫ x, q x * {z : X | f z = hY z}.indicator (1 : X → ℝ) x ∂μX := by
    rw [accCls_def, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nn x)]
  have hacc_int : Integrable (fun x ↦ q x * {z : X | f z = hY z}.indicator (1 : X → ℝ) x) μX := by
    refine hq_int.mono' (hq_meas.mul (measurable_const.indicator hset_eq)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x)]
    by_cases hx : f x = hY x <;> simp [hx, hq_nn x]
  rw [hacc_eq, hdec.integral_eq hmeas_orb.aemeasurable hacc_int]
  have horb_int : IntegrableOn
      (fun x ↦ ∫ z, q z * {w : X | f w = hY w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x)
      F ν :=
    hdec.integrable_orbitIntegral hmeas_orb hacc_int
  classical
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hcard)
  have hle_pt : ∀ x : X, majorityOrbitDissent (orbitMeasure μG α) q f x ≤
      ∫ z, q z * {w : X | f w = hY w}.indicator (1 : X → ℝ) z ∂orbitMeasure μG α x := by
    intro x
    have hmem : hY x ∈ ({a, b} : Finset Y) := huniv ▸ Finset.mem_univ (hY x)
    obtain ⟨y', hiff⟩ : ∃ y' : Y, ∀ u : Y, u = hY x ↔ u ≠ y' := by
      rcases Finset.mem_insert.1 hmem with rfl | hxb
      · refine ⟨b, fun u ↦ ?_⟩
        have hu : u = hY x ∨ u = b := by
          simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({hY x, b} : Finset Y))
        rcases hu with rfl | rfl <;> simp [hab, hab.symm]
      · rw [Finset.mem_singleton.1 hxb]
        refine ⟨a, fun u ↦ ?_⟩
        have hu : u = a ∨ u = b := by
          simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({a, b} : Finset Y))
        rcases hu with rfl | rfl <;> simp [hab, hab.symm]
    have hset_y' : MeasurableSet {w : X | f w ≠ y'} :=
      hdiag_eq.compl.preimage (hf.prodMk measurable_const)
    have hm_eq : Measurable fun z ↦ q z * {w : X | f w = hY w}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hset_eq)
    have hm_y' : Measurable fun z ↦ q z * {w : X | f w ≠ y'}.indicator (1 : X → ℝ) z :=
      hq_meas.mul (measurable_const.indicator hset_y')
    refine (majorityOrbitDissent_le (orbitMeasure μG α) q f x y').trans_eq ?_
    rw [integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm_y'.aestronglyMeasurable,
      integral_orbitMeasure_real (hdec.measurable_smul_left x) (hdec.measurable_weight_apply x)
        (hdec.weight_nonneg x) hm_eq.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hhx : hY (g • x) = hY x := isInvariant_iff.1 hhY_inv g x
    have hfg_iff := hiff (f (g • x))
    by_cases hfg : f (g • x) = hY x
    · have ind1 : {w : X | f w ≠ y'}.indicator (1 : X → ℝ) (g • x) = 1 :=
        Set.indicator_of_mem (hfg_iff.1 hfg) _
      have ind2 : {w : X | f w = hY w}.indicator (1 : X → ℝ) (g • x) = 1 :=
        Set.indicator_of_mem (hfg.trans hhx.symm) _
      dsimp only; rw [ind1, ind2]
    · have hy' : f (g • x) = y' := by by_contra hne; exact hfg (hfg_iff.2 hne)
      have ind1 : {w : X | f w ≠ y'}.indicator (1 : X → ℝ) (g • x) = 0 :=
        Set.indicator_of_notMem (not_not.2 hy') _
      have ind2 : {w : X | f w = hY w}.indicator (1 : X → ℝ) (g • x) = 0 :=
        Set.indicator_of_notMem (fun (heq : f (g • x) = hY (g • x)) ↦ hfg (heq.trans hhx)) _
      dsimp only; rw [ind1, ind2]
  have hdiss_meas := measurable_majorityOrbitDissent hdec hq_meas hf
  have hdiss_int : IntegrableOn (majorityOrbitDissent (orbitMeasure μG α) q f) F ν := by
    refine horb_int.mono' hdiss_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (majorityOrbitDissent_nonneg (orbitMeasure μG α) hq_nn f x)]
    exact hle_pt x
  exact integral_mono_ae hdiss_int horb_int (ae_of_all _ hle_pt)

/-- When `Fintype.card Y = 2` and `μP` is a probability measure supported on `[0, 1]`, if `m`
lower-bounds the fiberwise integrated majority orbit dissent on `μP`-almost every fiber `p`, then
`ece μP κ f h ≤ 1 - m` unconditionally. -/
theorem ece_le_one_sub_min_fiber_dissent_of_card_two
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] (hsupp : μP (Icc (0 : ℝ) 1)ᶜ = 0)
    {κ : ℝ → Measure X} (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {Fp : ℝ → Set X} {μFp νp : ℝ → Measure X} {μG : Measure G} [SFinite μG]
    {αp : ℝ → X → G → ℝ} {qp : ℝ → X → ℝ}
    {f : X → Y} (hf : Measurable f) {h : X → Y × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h)) (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    {m : ℝ}
    (hfiber : ∀ᵐ p ∂μP,
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (qp p x)) ∧
        IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧
        Measurable (qp p) ∧ (∀ x, 0 ≤ qp p x) ∧ Integrable (qp p) (μFp p) ∧
        m ≤ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p) :
    ece μP κ f h ≤ 1 - m := by
  have hae_bounds : ∀ᵐ p ∂μP,
      p ∈ Icc (0 : ℝ) 1 ∧ m ≤ fiberAcc κ f (Prod.fst ∘ h) p ∧
        fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - m := by
    filter_upwards [mem_ae_iff.mpr hsupp, hprob, hfiber] with p hpIcc hκp hp
    obtain ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int, hm_le⟩ := hp
    have hκp' : IsProbabilityMeasure ((μFp p).withDensity fun x ↦ ENNReal.ofReal (qp p x)) :=
      hκ_eq ▸ hκp
    have hb := @accCls_withDensity_bounds_of_card_two G X Y _ _ _ _ _ _ hcard _ _ _ _
      (Fp p) (μFp p) (νp p) μG _ (αp p) hdec (qp p) hqp_meas hqp_nn hqp_int hκp'
      f (Prod.fst ∘ h) hf hhY_meas hhY_inv
    rw [fiberAcc_def, hκ_eq]
    exact ⟨hpIcc, hm_le.trans hb.1, hb.2.trans (by linarith)⟩
  have h1m_nn : 0 ≤ 1 - m := by
    obtain ⟨p, _, hm1, hm2⟩ := hae_bounds.exists
    linarith
  rw [ece_def]
  by_cases hint : Integrable (fun p ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP
  · have hae_abs : ∀ᵐ p ∂μP, |fiberAcc κ f (Prod.fst ∘ h) p - p| ≤ 1 - m := by
      filter_upwards [hae_bounds] with p ⟨⟨hp0, hp1⟩, hm1, hm2⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP
        ≤ ∫ _ : ℝ, (1 - m) ∂μP := integral_mono_ae hint (integrable_const (1 - m)) hae_abs
      _ = 1 - m := by simp
  · rw [integral_undef hint]
    exact h1m_nn

/-- Rescaled continuous expected calibration error upper bound: if on `μP`-almost every
high-accuracy fiber `p ∈ P₂ = {p | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}`, the renormalized
fiber density satisfies `q x / M ≤ qp p x` (`0 < M`) and the unnormalized fiber orbit dissent
satisfies `c * k_star ≤ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) q f x ∂νp p`,
then `ece μP κ f h ≤ 1 / 2 + (∫ p, |1 / 2 - p| ∂μP) - (c / M) * k_star * μP.real P₂`. -/
theorem ece_le_rescaled_orbitDissent
    {G X Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
    [Fintype Y] [Nonempty Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μP : Measure ℝ} [IsProbabilityMeasure μP] {κ : ℝ → Measure X}
    (hprob : ∀ᵐ p ∂μP, IsProbabilityMeasure (κ p))
    {Fp : ℝ → Set X} {μFp νp : ℝ → Measure X} {μG : Measure G} [SFinite μG]
    {αp : ℝ → X → G → ℝ} {qp : ℝ → X → ℝ}
    {q : X → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    {f : X → Y} (hf : Measurable f) {h : X → Y × ℝ}
    (hhY_meas : Measurable (Prod.fst ∘ h)) (hhY_inv : IsInvariant G (Prod.fst ∘ h))
    (hacc_meas : AEStronglyMeasurable (fiberAcc κ f (Prod.fst ∘ h)) μP)
    (hid : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP)
    {M c k_star : ℝ} (hM : 0 < M)
    (hfiber : ∀ᵐ p ∂μP, 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p →
      κ p = (μFp p).withDensity (fun x ↦ ENNReal.ofReal (qp p x)) ∧
        IsOrbitDecomposition G (Fp p) (μFp p) (νp p) μG (αp p) ∧
        Measurable (qp p) ∧ (∀ x, 0 ≤ qp p x) ∧ Integrable (qp p) (μFp p) ∧
        (∀ x, q x / M ≤ qp p x) ∧
        c * k_star ≤ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) q f x ∂νp p) :
    ece μP κ f h ≤
      1 / 2 + (∫ p, |1 / 2 - p| ∂μP) -
        (c / M) * k_star * μP.real {p : ℝ | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} := by
  have hdiag : MeasurableSet {w : Y × Y | w.1 ≠ w.2} := isOpen_discrete _ |>.measurableSet
  refine ece_le_min_fiber_majorityOrbitDissent
    (Fp := Fp) (μFp := μFp) (νp := νp) (μG := μG) (αp := αp) (qp := qp)
    hprob hf hhY_meas hhY_inv hacc_meas hid ?_
  filter_upwards [hfiber] with p hp hp_ge
  obtain ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int, hqM, hck⟩ := hp hp_ge
  refine ⟨hκ_eq, hdec, hqp_meas, hqp_nn, hqp_int, ?_⟩
  have hmeas_orb : Measurable (orbitMeasure μG (αp p)) :=
    @IsOrbitDecomposition.measurable_orbitMeasure G X _ _ _ _
      (Fp p) (μFp p) (νp p) μG _ (αp p) hdec
  have hqp_bind : Integrable (qp p) ((νp p).bind (orbitMeasure μG (αp p))) :=
    hdec.bind_eq ▸ hqp_int
  have hqp_ae : ∀ᵐ x ∂(νp p).restrict (Fp p), Integrable (qp p) (orbitMeasure μG (αp p) x) := by
    rw [@IsOrbitDecomposition.restrict_eq_self G X _ _ _ _ (Fp p) (μFp p) (νp p) μG (αp p) hdec]
    exact (Measure.integrable_bind_iff hmeas_orb hqp_bind.aestronglyMeasurable).1 hqp_bind |>.1
  have hdens_int : IntegrableOn (orbitDensity (orbitMeasure μG (αp p)) (qp p)) (Fp p) (νp p) := by
    rw [funext (orbitDensity_def _ _)]
    exact hdec.integrable_orbitIntegral hmeas_orb hqp_int
  have hdiss_qp_meas := @measurable_majorityOrbitDissent G X Y _ _ _ _ _ _ _ _ _ _
    (Fp p) (μFp p) (νp p) μG _ (αp p) hdec (qp p) hqp_meas f hf
  have hdiss_q_meas := @measurable_majorityOrbitDissent G X Y _ _ _ _ _ _ _ _ _ _
    (Fp p) (μFp p) (νp p) μG _ (αp p) hdec q hq_meas f hf
  have hpt_ae : ∀ᵐ x ∂(νp p).restrict (Fp p),
      M⁻¹ * majorityOrbitDissent (orbitMeasure μG (αp p)) q f x ≤
        majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∧
      majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ≤
        orbitDensity (orbitMeasure μG (αp p)) (qp p) x := by
    filter_upwards [hqp_ae] with x hqpx
    have hqx : Integrable q (orbitMeasure μG (αp p) x) := by
      refine (hqpx.const_mul M).mono' hq_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hq_nn z)]
      have := hqM z
      exact (div_le_iff₀ hM).1 this |>.trans_eq (mul_comm _ _)
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hy₀_set : MeasurableSet {w : X | f w ≠ y₀} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hy₀_int : Integrable (fun z ↦ qp p z * {w : X | f w ≠ y₀}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG (αp p) x) :=
      hqpx.mono' (hqp_meas.mul (measurable_const.indicator hy₀_set)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqp_nn z)]
          by_cases hz : f z = y₀ <;> simp [hz, hqp_nn z])
    have hd_le : majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ≤
        orbitDensity (orbitMeasure μG (αp p)) (qp p) x := by
      refine (majorityOrbitDissent_le (orbitMeasure μG (αp p)) (qp p) f x y₀).trans ?_
      rw [orbitDensity_def]
      exact integral_mono hy₀_int hqpx fun z ↦ by
        by_cases hz : f z = y₀ <;> simp [hz, hqp_nn z]
    refine ⟨?_, hd_le⟩
    rw [majorityOrbitDissent_def _ (qp p) f x]
    refine Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ ?_
    have hy_set : MeasurableSet {w : X | f w ≠ y} :=
      hdiag.preimage (hf.prodMk measurable_const)
    have hy_qp_int : Integrable (fun z ↦ qp p z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG (αp p) x) :=
      hqpx.mono' (hqp_meas.mul (measurable_const.indicator hy_set)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqp_nn z)]
          by_cases hz : f z = y <;> simp [hz, hqp_nn z])
    have hy_q_int0 : Integrable (fun z ↦ q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z)
        (orbitMeasure μG (αp p) x) :=
      hqx.mono' (hq_meas.mul (measurable_const.indicator hy_set)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn z)]
          by_cases hz : f z = y <;> simp [hz, hq_nn z])
    have hy_q_int := hy_q_int0.const_mul M⁻¹
    calc M⁻¹ * majorityOrbitDissent (orbitMeasure μG (αp p)) q f x
        ≤ M⁻¹ * ∫ z, q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
            ∂orbitMeasure μG (αp p) x :=
          mul_le_mul_of_nonneg_left (majorityOrbitDissent_le _ q f x y) (inv_nonneg.2 hM.le)
      _ = ∫ z, M⁻¹ * (q z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z)
            ∂orbitMeasure μG (αp p) x := (integral_const_mul _ _).symm
      _ ≤ ∫ z, qp p z * {w : X | f w ≠ y}.indicator (1 : X → ℝ) z
            ∂orbitMeasure μG (αp p) x := by
          refine integral_mono hy_q_int hy_qp_int fun z ↦ ?_
          have hmz : M⁻¹ * q z ≤ qp p z := by
            simpa [div_eq_inv_mul] using hqM z
          by_cases hz : f z = y <;> simp [hz, hmz]
  have hdiss_qp_int :
      IntegrableOn (majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f) (Fp p) (νp p) := by
    refine hdens_int.mono' hdiss_qp_meas.aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with x ⟨_, h2⟩
    rw [Real.norm_of_nonneg (majorityOrbitDissent_nonneg _ hqp_nn f x)]
    exact h2
  have hdiss_q_int : IntegrableOn
      (fun x ↦ M⁻¹ * majorityOrbitDissent (orbitMeasure μG (αp p)) q f x) (Fp p) (νp p) := by
    refine hdiss_qp_int.mono' (hdiss_q_meas.const_mul M⁻¹).aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with x ⟨h1, _⟩
    have hnn := mul_nonneg (inv_nonneg.2 hM.le)
      (majorityOrbitDissent_nonneg (orbitMeasure μG (αp p)) hq_nn f x)
    rw [Real.norm_of_nonneg hnn]
    exact h1
  calc (c / M) * k_star = M⁻¹ * (c * k_star) := by ring
    _ ≤ M⁻¹ * ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) q f x ∂νp p :=
        mul_le_mul_of_nonneg_left hck (inv_nonneg.2 hM.le)
    _ = ∫ x in Fp p, M⁻¹ * majorityOrbitDissent (orbitMeasure μG (αp p)) q f x ∂νp p :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x in Fp p, majorityOrbitDissent (orbitMeasure μG (αp p)) (qp p) f x ∂νp p :=
        integral_mono_ae hdiss_q_int hdiss_qp_int (hpt_ae.mono fun _ h ↦ h.1)

end InvariantUpperBounds

end Papers.arxiv_2510_21691

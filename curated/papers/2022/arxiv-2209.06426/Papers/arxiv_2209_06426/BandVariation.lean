module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06426.SlicesAndUSF

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Multi-Dimensional Unlimited Sampling: Intra-Band Variation and Neighboring-Band Offsets

Intra-band variation bounds and neighboring-band initial-constant stability for the
multi-dimensional modulo-hysteresis operator (`arXiv:2209.06426v1`, Section 3.4 &
`Proofs/BoundDelfB.tex`):

1. **Intra-band oscillation and variation bounds (`\label{cor:bound_fB}`,
   `\label{eq:suff_cond_Delf}`)**: pointwise oscillation bound `bandOscillation_le`, global
   variation bound `intraBandVar_le`, and sufficient small-variation condition
   `intraBandVar_lt_of_mul_lt`.
2. **Neighboring-band initial constant variation (`\label{prop:variation_Mb}`)**: characterization
   `closure_rectBand_eq` of `closure (rectBand B b)`, supremum/infimum invariance
   `sSup_image_closure_rectBand` and `sInf_image_closure_rectBand`, shared boundary point
   `nonempty_closure_rectBand_inter_of_neighboringBands`, adjacent-band infimum gap
   `sInf_firstSlice_sub_lt_half_of_neighboringBands`, and unit-step variation
   `bandInitConst_sub_mem_triple` / `abs_bandInitConst_sub_le_one`.

## Main declarations

* `Papers.«arxiv-2209.06426».bandOscillation_le`
* `Papers.«arxiv-2209.06426».intraBandVar_le`
* `Papers.«arxiv-2209.06426».intraBandVar_lt_of_mul_lt`
* `Papers.«arxiv-2209.06426».closure_rectBand_eq`
* `Papers.«arxiv-2209.06426».sSup_image_closure_rectBand`
* `Papers.«arxiv-2209.06426».sInf_image_closure_rectBand`
* `Papers.«arxiv-2209.06426».nonempty_closure_rectBand_inter_of_neighboringBands`
* `Papers.«arxiv-2209.06426».sInf_firstSlice_sub_lt_half_of_neighboringBands`
* `Papers.«arxiv-2209.06426».bandInitConst_sub_mem_triple`
* `Papers.«arxiv-2209.06426».abs_bandInitConst_sub_le_one`

## Source correspondence

From `arXiv:2209.06426v1` (`1script.tex`, `Proofs/BoundDelfB.tex`):
* `\label{cor:bound_fB}` (`1script.tex:383-389`, `Proofs/BoundDelfB.tex:1-29`):
  `bandOscillation_le`, `intraBandVar_le`.
* `\label{eq:suff_cond_Delf}` (`1script.tex:411-413`):
  `intraBandVar_lt_of_mul_lt`.
* `\label{eq:sup_def_via_max}`, `\label{eq:particular_Del_fB_bound}`, `\label{prop:variation_Mb}`
  (`1script.tex:407-438`): `closure_rectBand_eq`, `sSup_image_closure_rectBand`,
  `sInf_image_closure_rectBand`, `nonempty_closure_rectBand_inter_of_neighboringBands`,
  `sInf_firstSlice_sub_lt_half_of_neighboringBands`, `bandInitConst_sub_mem_triple`,
  `abs_bandInitConst_sub_le_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Intra-Band Oscillation and Global Variation Bounds -/

section IntraBandVariation

private theorem norm_joinCoords_sub_joinCoords_sq {D : ℕ} (x₁ : ℝ)
    (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) :
    ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ^ 2 =
      ∑ j : Fin (D - 1), (xbar j - ybar j) ^ 2 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hxy : xbar = ybar := by ext ⟨i, hi⟩; omega
    subst hxy
    simp
  · have : NeZero D := ⟨hD.ne'⟩
    rw [← dist_eq_norm, dist_joinCoords_sq, sub_self, zero_pow two_ne_zero, zero_add,
      dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]

private theorem norm_joinCoords_sub_le_sqrt_sub_one {D : ℕ} {B : ℝ} (hB : 0 < B)
    {b : Fin (D - 1) → ℤ} {xbar ybar : EuclideanSpace ℝ (Fin (D - 1))}
    (hx : xbar ∈ rectBand B b) (hy : ybar ∈ rectBand B b) (x₁ : ℝ) :
    ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ≤ B * Real.sqrt ((D - 1 : ℕ) : ℝ) := by
  have hsq : ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ^ 2 ≤ ((D - 1 : ℕ) : ℝ) * B ^ 2 := by
    rw [norm_joinCoords_sub_joinCoords_sq]
    calc ∑ j : Fin (D - 1), (xbar j - ybar j) ^ 2
        ≤ ∑ _ : Fin (D - 1), B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨hxlo, hxhi⟩ := mem_rectBand_iff.mp hx j
          obtain ⟨hylo, hyhi⟩ := mem_rectBand_iff.mp hy j
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg hB.le]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = ((D - 1 : ℕ) : ℝ) * B ^ 2 := by simp
  calc ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖
      = Real.sqrt (‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((D - 1 : ℕ) : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B * Real.sqrt ((D - 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB.le, mul_comm]

private theorem norm_joinCoords_sub_le {D : ℕ} {B : ℝ} (hB : 0 < B)
    {b : Fin (D - 1) → ℤ} {xbar ybar : EuclideanSpace ℝ (Fin (D - 1))}
    (hx : xbar ∈ rectBand B b) (hy : ybar ∈ rectBand B b) (x₁ : ℝ) :
    ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ≤ B * Real.sqrt (D : ℝ) :=
  (norm_joinCoords_sub_le_sqrt_sub_one hB hx hy x₁).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le D 1))) hB.le)

/-- Pointwise intra-band oscillation bound (`Proofs/BoundDelfB.tex:2-7`):
for `0 < B`, `sup_{x̄ ∈ R_b} f_{x̄}(x₁) - inf_{x̄ ∈ R_b} f_{x̄}(x₁) ≤ ‖f‖_∞ * (B * √D) * ‖Ω‖₂`. -/
theorem bandOscillation_le {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    bandOscillation V B f b x₁ ≤
      supNorm f * (B * Real.sqrt (D : ℝ)) * ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ := by
  let M : ℝ :=
    supNorm f * (B * Real.sqrt (D : ℝ)) * ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖
  let S : Set ℝ := (fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b
  have hS_ne : S.Nonempty := (rectBand_nonempty hB b).image _
  have hdiff : ∀ xbar ∈ rectBand B b, ∀ ybar ∈ rectBand B b,
      firstSlice V f xbar x₁ ≤ firstSlice V f ybar x₁ + M := by
    intro xbar hx ybar hy
    have h1 := (le_abs_self _).trans (abs_firstSlice_sub_le hV hΩ hf xbar ybar x₁ x₁)
    have h2 : ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ≤ M := by
      have hnn : 0 ≤ ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f :=
        mul_nonneg (norm_nonneg _) (supNorm_nonneg f)
      calc ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
            ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖
          ≤ ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
              (B * Real.sqrt (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (norm_joinCoords_sub_le hB hx hy x₁) hnn
        _ = M := by dsimp only [M]; ring
    linarith
  have hsup : ∀ ybar ∈ rectBand B b, sSup S - M ≤ firstSlice V f ybar x₁ := fun ybar hy ↦ by
    have hle : sSup S ≤ firstSlice V f ybar x₁ + M :=
      csSup_le hS_ne (by rintro _ ⟨xbar, hx, rfl⟩; exact hdiff xbar hx ybar hy)
    linarith
  have hinf : sSup S - M ≤ sInf S :=
    le_csInf hS_ne (by rintro _ ⟨ybar, hy, rfl⟩; exact hsup ybar hy)
  rw [bandOscillation_def]
  linarith

/-- **Corollary 1 (`\label{cor:bound_fB}`, `1script.tex:383-388`)**:
global intra-band variation satisfies `D f ≤ ‖f‖_∞ * (B * √D) * ‖Ω‖₂` for `0 < B`. -/
theorem intraBandVar_le {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    intraBandVar V B f ≤
      supNorm f * (B * Real.sqrt (D : ℝ)) * ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ := by
  rw [intraBandVar_def]
  exact csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨⟨b, x₁⟩, rfl⟩; exact bandOscillation_le hV hΩ hB hf b x₁)

/-- Sufficient intra-band variation condition (`\label{eq:suff_cond_Delf}`, `1script.tex:411`):
`‖f‖_∞ * (B * √D) * ‖Ω‖₂ < min (h / 2) (2 * λ - 3 * h)` implies
`D f < min (h / 2) (2 * lam - 3 * h)`. -/
theorem intraBandVar_lt_of_mul_lt {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h)) :
    intraBandVar V B f < min (h / 2) (2 * lam - 3 * h) :=
  (intraBandVar_le hV hΩ hB hf).trans_lt hsuff

end IntraBandVariation

/-! ### 2. Closure of Rectangular Bands and Variation of `M_b` Across Neighboring Bands -/

section NeighboringBandVariation

/-- Topological closure of the half-open rectangular band `rectBand B b` (`0 < B`):
`cl(R_b) = ∏_{j} [b_j B, (b_j + 1) B]`. -/
theorem closure_rectBand_eq {D : ℕ} {B : ℝ} (hB : 0 < B) (b : Fin (D - 1) → ℤ) :
    closure (rectBand B b) =
      {xbar | ∀ j : Fin (D - 1), (b j : ℝ) * B ≤ xbar j ∧ xbar j ≤ ((b j : ℝ) + 1) * B} := by
  let C : Set (EuclideanSpace ℝ (Fin (D - 1))) :=
    {xbar | ∀ j : Fin (D - 1), (b j : ℝ) * B ≤ xbar j ∧ xbar j ≤ ((b j : ℝ) + 1) * B}
  have hsub : rectBand B b ⊆ C := fun xbar hx j ↦
    ⟨(mem_rectBand_iff.mp hx j).1, (mem_rectBand_iff.mp hx j).2.le⟩
  have hclosed : IsClosed C := by
    have hC_eq : C = ⋂ j : Fin (D - 1),
        ({xbar : EuclideanSpace ℝ (Fin (D - 1)) | (b j : ℝ) * B ≤ xbar j} ∩
          {xbar : EuclideanSpace ℝ (Fin (D - 1)) | xbar j ≤ ((b j : ℝ) + 1) * B}) := by
      ext xbar; simp [C]
    rw [hC_eq]
    refine isClosed_iInter fun j ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    · exact isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const
  refine le_antisymm (closure_minimal hsub hclosed) fun xbar hx ↦ ?_
  let u : ℕ → EuclideanSpace ℝ (Fin (D - 1)) := fun n ↦
    WithLp.toLp 2 fun j ↦ min (xbar j) ((b j : ℝ) * B + (1 - 1 / ((n : ℝ) + 2)) * B)
  have hu_mem : ∀ n : ℕ, u n ∈ rectBand B b := fun n ↦ by
    rw [mem_rectBand_iff]; intro j
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (b j : ℝ) * B ≤ (b j : ℝ) * B + (1 - 1 / ((n : ℝ) + 2)) * B :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hdiv_le) hB.le)
    have h2 : (b j : ℝ) * B + (1 - 1 / ((n : ℝ) + 2)) * B < ((b j : ℝ) + 1) * B := by
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
      nlinarith
    exact ⟨le_min (hx j).1 h1, min_lt_iff.mpr (Or.inr h2)⟩
  have hu_tendsto : Tendsto u atTop (nhds xbar) := by
    have hpi : Tendsto (fun n : ℕ ↦ fun j : Fin (D - 1) ↦
        min (xbar j) ((b j : ℝ) * B + (1 - 1 / ((n : ℝ) + 2)) * B)) atTop
        (nhds fun j : Fin (D - 1) ↦ xbar j) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      have hlim : Tendsto (fun n : ℕ ↦ (b j : ℝ) * B + (1 - 1 / ((n : ℝ) + 2)) * B) atTop
          (nhds (((b j : ℝ) + 1) * B)) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const B
        have h2 := (tendsto_const_nhds (x := (b j : ℝ) * B)).add h1
        simpa [add_mul, one_mul, sub_zero] using h2
      simpa [min_eq_left (hx j).2] using (tendsto_const_nhds (x := xbar j)).min hlim
    exact (EuclideanSpace.equiv (Fin (D - 1)) ℝ).symm.continuous.continuousAt.tendsto.comp hpi
  exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

private theorem isBounded_rectBand_box {D : ℕ} (B : ℝ) (b : Fin (D - 1) → ℤ) :
    Bornology.IsBounded (rectBand B b) := by
  let c : Fin (D - 1) → ℝ := fun j ↦ max (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (D - 1))))
    (r := Real.sqrt (∑ j : Fin (D - 1), c j ^ 2))).subset fun xbar hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨hlo, hhi⟩ := mem_rectBand_iff.mp hx j
  have hc0 : 0 ≤ c j := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : -c j ≤ (b j : ℝ) * B := by
    linarith [neg_abs_le ((b j : ℝ) * B), le_max_left (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  have h2 : ((b j : ℝ) + 1) * B ≤ c j := by
    linarith [le_abs_self (((b j : ℝ) + 1) * B),
      le_max_right (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  rw [Real.norm_eq_abs]; refine sq_le_sq.mpr ?_
  rw [abs_abs, abs_of_nonneg hc0]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Supremum of a continuous function over `closure (rectBand B b)` equals its supremum over
`rectBand B b` (`\label{eq:sup_def_via_max}`, `1script.tex:420-421`). -/
theorem sSup_image_closure_rectBand {D : ℕ} {B : ℝ} (hB : 0 < B) (b : Fin (D - 1) → ℤ)
    {g : EuclideanSpace ℝ (Fin (D - 1)) → ℝ} (hg : Continuous g) :
    sSup (g '' closure (rectBand B b)) = sSup (g '' rectBand B b) := by
  have hne : (rectBand B b).Nonempty := rectBand_nonempty hB b
  have hbdd_clos : BddAbove (g '' closure (rectBand B b)) :=
    ((isBounded_rectBand_box B b).isCompact_closure.image hg).bddAbove
  have hbdd : BddAbove (g '' rectBand B b) := hbdd_clos.mono (Set.image_mono subset_closure)
  refine le_antisymm ?_ (csSup_le_csSup hbdd_clos (hne.image g) (Set.image_mono subset_closure))
  refine csSup_le ((hne.mono subset_closure).image g) ?_
  rintro _ ⟨x, hx, rfl⟩
  by_contra! hlt
  have hnhds : g ⁻¹' Set.Ioi (sSup (g '' rectBand B b)) ∈ nhds x :=
    hg.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)
  obtain ⟨z, hz_gt, hz_mem⟩ := mem_closure_iff_nhds.mp hx _ hnhds
  exact not_lt_of_ge (le_csSup hbdd ⟨z, hz_mem, rfl⟩) hz_gt

/-- Infimum of a continuous function over `closure (rectBand B b)` equals its infimum over
`rectBand B b` (`\label{eq:sup_def_via_max}`, `1script.tex:422-423`). -/
theorem sInf_image_closure_rectBand {D : ℕ} {B : ℝ} (hB : 0 < B) (b : Fin (D - 1) → ℤ)
    {g : EuclideanSpace ℝ (Fin (D - 1)) → ℝ} (hg : Continuous g) :
    sInf (g '' closure (rectBand B b)) = sInf (g '' rectBand B b) := by
  have hne : (rectBand B b).Nonempty := rectBand_nonempty hB b
  have hbdd_clos : BddBelow (g '' closure (rectBand B b)) :=
    ((isBounded_rectBand_box B b).isCompact_closure.image hg).bddBelow
  have hbdd : BddBelow (g '' rectBand B b) := hbdd_clos.mono (Set.image_mono subset_closure)
  refine le_antisymm (csInf_le_csInf hbdd_clos (hne.image g) (Set.image_mono subset_closure)) ?_
  refine le_csInf ((hne.mono subset_closure).image g) ?_
  rintro _ ⟨x, hx, rfl⟩
  by_contra! hlt
  have hnhds : g ⁻¹' Set.Iio (sInf (g '' rectBand B b)) ∈ nhds x :=
    hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
  obtain ⟨z, hz_lt, hz_mem⟩ := mem_closure_iff_nhds.mp hx _ hnhds
  exact not_lt_of_ge (csInf_le hbdd ⟨z, hz_mem, rfl⟩) hz_lt

/-- Neighboring rectangular bands share at least one boundary point in their closures
(`1script.tex:417-418`). -/
theorem nonempty_closure_rectBand_inter_of_neighboringBands {D : ℕ} {B : ℝ} (hB : 0 < B)
    {b bstar : Fin (D - 1) → ℤ} (hb : bstar ∈ neighboringBands b) :
    (closure (rectBand B b) ∩ closure (rectBand B bstar)).Nonempty := by
  obtain ⟨jstar, hjstar, hother⟩ := mem_neighboringBands_iff.mp hb
  let xbar : EuclideanSpace ℝ (Fin (D - 1)) :=
    WithLp.toLp 2 fun j ↦ if bstar j = b j + 1 then (bstar j : ℝ) * B else (b j : ℝ) * B
  refine ⟨xbar, ?_, ?_⟩
  · rw [closure_rectBand_eq hB b]
    intro j
    dsimp only [xbar]
    split_ifs with hstep
    · rw [hstep]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨le_rfl, by nlinarith⟩
  · rw [closure_rectBand_eq hB bstar]
    intro j
    dsimp only [xbar]
    split_ifs with hstep
    · exact ⟨le_rfl, by nlinarith⟩
    · by_cases hj : j = jstar
      · subst hj
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp (by exact_mod_cast hjstar :
            |(bstar j - b j : ℝ)| = 1) with h1 | h1
        · exact absurd (by exact_mod_cast (by linarith : (bstar j : ℝ) = b j + 1)) hstep
        · have hb_eq : b j = bstar j + 1 :=
            by exact_mod_cast (by linarith : (b j : ℝ) = bstar j + 1)
          rw [hb_eq]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
      · rw [← hother j hj]
        exact ⟨le_rfl, by nlinarith⟩

/-- Adjacent-band infimum gap bound (`1script.tex:431-433`):
under `\label{eq:suff_cond_Delf}`, `inf_{R_{b*}} f_{x̄}(0) - inf_{R_b} f_{x̄}(0) < h / 2` for
`b* ∈ neighboringBands b`. -/
theorem sInf_firstSlice_sub_lt_half_of_neighboringBands {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    {b bstar : Fin (D - 1) → ℤ} (hb : bstar ∈ neighboringBands b) :
    sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B bstar) -
      sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) < h / 2 := by
  let g : EuclideanSpace ℝ (Fin (D - 1)) → ℝ := fun xbar ↦ firstSlice V f xbar 0
  have hg : Continuous g := by
    have hVlin :
        Continuous (V.toEuclideanLin : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :=
      (V.toEuclideanLin).toContinuousLinearMap.continuous
    rw [show g = fun xbar ↦ f (V.toEuclideanLin (joinCoords 0 xbar)) from funext fun xbar ↦ by
      simp [g, firstSlice_def]]
    exact hf.continuous.comp
      (hVlin.comp (continuous_joinCoords.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨x₀, hx₀_b, hx₀_bs⟩ := nonempty_closure_rectBand_inter_of_neighboringBands hB hb
  have hbdd_b : BddAbove (g '' closure (rectBand B b)) :=
    ((isBounded_rectBand_box B b).isCompact_closure.image hg).bddAbove
  have hbdd_bs : BddBelow (g '' closure (rectBand B bstar)) :=
    ((isBounded_rectBand_box B bstar).isCompact_closure.image hg).bddBelow
  have hinf_le_sup : sInf (g '' rectBand B bstar) ≤ sSup (g '' rectBand B b) := by
    calc sInf (g '' rectBand B bstar)
        = sInf (g '' closure (rectBand B bstar)) :=
          (sInf_image_closure_rectBand hB bstar hg).symm
      _ ≤ g x₀ := csInf_le hbdd_bs ⟨x₀, hx₀_bs, rfl⟩
      _ ≤ sSup (g '' closure (rectBand B b)) := le_csSup hbdd_b ⟨x₀, hx₀_b, rfl⟩
      _ = sSup (g '' rectBand B b) := sSup_image_closure_rectBand hB b hg
  have hosc : sSup (g '' rectBand B b) - sInf (g '' rectBand B b) < h / 2 := by
    have h1 : bandOscillation V B f b 0 < h / 2 :=
      (bandOscillation_le hV hΩ hB hf b 0).trans_lt (hsuff.trans_le (min_le_left _ _))
    simpa [bandOscillation_def, g] using h1
  linarith

private theorem floor_sub_le_one_of_sub_lt_one {x y : ℝ} (hxy : y - x < 1) :
    ⌊y⌋ ≤ ⌊x⌋ + 1 := by
  have hy : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hx : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hlt : (⌊y⌋ : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊y⌋ < ⌊x⌋ + 2 := Int.cast_lt.mp hlt
  omega

/-- **Proposition 5 (`\label{prop:variation_Mb}`, `1script.tex:407-415`)**:
under `\label{eq:suff_cond_Delf}` with `0 < B` and `0 < h`, the initial integer offsets `M_{b*}`
and `M_b` of neighboring bands satisfy `M_{b*} - M_b ∈ {-1, 0, 1}`. -/
theorem bandInitConst_sub_mem_triple {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) {bstar : Fin (D - 1) → ℤ} (hb : bstar ∈ neighboringBands b) :
    bandInitConst V B lam h f bstar - bandInitConst V B lam h f b ∈ ({-1, 0, 1} : Set ℤ) := by
  have hgap1 := sInf_firstSlice_sub_lt_half_of_neighboringBands hV hΩ hB hf hsuff hb
  have hgap2 := sInf_firstSlice_sub_lt_half_of_neighboringBands hV hΩ hB hf hsuff
    (mem_neighboringBands_comm.mp hb)
  let x : ℝ := (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) + lam) / h
  let y : ℝ := (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B bstar) + lam) / h
  have hyx : y - x < 1 := by
    have hdiv : y - x = (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B bstar) -
        sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b)) / h := by
      dsimp only [x, y]; ring
    rw [hdiv, div_lt_one hh]
    linarith
  have hxy : x - y < 1 := by
    have hdiv : x - y = (sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b) -
        sInf ((fun xbar ↦ firstSlice V f xbar 0) '' rectBand B bstar)) / h := by
      dsimp only [x, y]; ring
    rw [hdiv, div_lt_one hh]
    linarith
  have hle1 : ⌊y⌋ ≤ ⌊x⌋ + 1 := floor_sub_le_one_of_sub_lt_one hyx
  have hle2 : ⌊x⌋ ≤ ⌊y⌋ + 1 := floor_sub_le_one_of_sub_lt_one hxy
  have hdiff : bandInitConst V B lam h f bstar - bandInitConst V B lam h f b = ⌊y⌋ - ⌊x⌋ := by
    rw [bandInitConst_def, bandInitConst_def]
    dsimp only [x, y]
    omega
  rw [hdiff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Absolute-value form `|M_{b*} - M_b| ≤ 1` of Proposition 5 (`\label{prop:variation_Mb}`). -/
theorem abs_bandInitConst_sub_le_one {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hsuff : supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) {bstar : Fin (D - 1) → ℤ} (hb : bstar ∈ neighboringBands b) :
    |bandInitConst V B lam h f bstar - bandInitConst V B lam h f b| ≤ 1 := by
  have hmem := bandInitConst_sub_mem_triple hV hΩ hB hh hf hsuff b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h0 | h2
  · rw [h1]; norm_num
  · rw [h0]; norm_num
  · rw [h2]; norm_num

end NeighboringBandVariation

end Papers.arxiv_2209_06426

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14518.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# $L_\infty$-Ball Leakage Recurrence and Optimal Uniform Noise

This module formalizes Section 4, Appendix C, and Appendix D of Issa, Esposito, and Gastpar,
*Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*:

* The dimensional recurrence `ballLeakageIntegral_succ_top_productDensity` and closed-form
  formula `ballLeakageIntegral_top_productDensity` for $h(d, \infty, f, r)$ when $f(x) =
  \prod_{i=1}^d f_0(x_i)$ with $f_0$ symmetric around $0$ and non-increasing on $[0, \infty)$.
* The per-step logarithmic bound expression `linfStepTerm_eq` and `log_linfStepTerm_eq` for
  Theorem 6 (`main.tex:443-448`, $L_\infty$ maximal leakage bound $d \log(1 + 2 r f_0(0))$).
* Definition and moment properties of the symmetric uniform density `uniformSymmetricDensity` on
  $[-\sigma \sqrt{3}, \sigma \sqrt{3}]$, bridged to `TauCeti.Probability.uniformPDFReal` and
  `TauCeti.Probability.uniformMeasure`.
* Theorem 7 (`main.tex:453-461`; `opt_noise_zero_density_ge` and `opt_noise_minimizes_linfBound`):
  among all symmetric unimodal probability densities with second moment at most $\sigma^2$, the
  uniform density $\mathcal{U}(-\sigma \sqrt{3}, \sigma \sqrt{3})$ minimizes $f_0(0)$ and therefore
  minimizes the $L_\infty$ generalization-leakage bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2302_14518

/-! ### 1. One-Dimensional Interval Supremum and $L_\infty$-Ball Supremum Splitting -/

private noncomputable def shiftSup1D (f₀ : ℝ → ℝ) (r w : ℝ) : ℝ :=
  ⨆ t : Set.Icc (-r) r, f₀ (w - t.1)

private lemma shiftSup1D_even {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    (r w : ℝ) : shiftSup1D f₀ r (-w) = shiftSup1D f₀ r w := by
  let e : Set.Icc (-r) r ≃ Set.Icc (-r) r :=
    { toFun := fun t => ⟨-t.1, by
        rcases t.2 with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩⟩
      invFun := fun t => ⟨-t.1, by
        rcases t.2 with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩⟩
      left_inv := fun t => Subtype.ext (neg_neg t.1)
      right_inv := fun t => Subtype.ext (neg_neg t.1) }
  refine Equiv.iSup_congr e fun t => ?_
  change f₀ (w - -t.1) = f₀ (-w - t.1)
  rw [show w - -t.1 = -(-w - t.1) by ring, hf_sym.1]

private lemma shiftSup1D_of_abs_le {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    {r w : ℝ} (hw : |w| ≤ r) : shiftSup1D f₀ r w = f₀ 0 := by
  have hw_mem : w ∈ Set.Icc (-r) r := abs_le.mp hw
  have hne : Nonempty (Set.Icc (-r) r) := ⟨⟨w, hw_mem⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc (-r) r => f₀ (w - t.1)) :=
    ⟨f₀ 0, by rintro _ ⟨t, rfl⟩; exact hf_sym.le_zero _⟩
  refine le_antisymm (ciSup_le fun t => hf_sym.le_zero _) ?_
  have h0 : f₀ (w - (⟨w, hw_mem⟩ : Set.Icc (-r) r).1) = f₀ 0 := by simp
  rw [← h0]
  exact le_ciSup hbdd ⟨w, hw_mem⟩

private lemma shiftSup1D_of_gt {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    {r w : ℝ} (hr : 0 ≤ r) (hw : r < w) : shiftSup1D f₀ r w = f₀ (w - r) := by
  have hr_mem : r ∈ Set.Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hne : Nonempty (Set.Icc (-r) r) := ⟨⟨r, hr_mem⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc (-r) r => f₀ (w - t.1)) :=
    ⟨f₀ 0, by rintro _ ⟨t, rfl⟩; exact hf_sym.le_zero _⟩
  refine le_antisymm (ciSup_le fun t => ?_) ?_
  · have h1 : 0 ≤ w - r := sub_nonneg.mpr hw.le
    have h2 : w - r ≤ w - t.1 := sub_le_sub_left t.2.2 w
    exact hf_sym.2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (h1.trans h2)) h2
  · exact le_ciSup hbdd ⟨r, hr_mem⟩

private lemma shiftSup1D_attained {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    {r : ℝ} (hr : 0 ≤ r) (w : ℝ) :
    ∃ t : Set.Icc (-r) r, f₀ (w - t.1) = shiftSup1D f₀ r w := by
  by_cases hw : |w| ≤ r
  · exact ⟨⟨w, abs_le.mp hw⟩, by simp [shiftSup1D_of_abs_le hf_sym hw]⟩
  · have hw_gt : r < |w| := lt_of_not_ge hw
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0] at hw_gt
      exact ⟨⟨r, ⟨by linarith, le_rfl⟩⟩, (shiftSup1D_of_gt hf_sym hr hw_gt).symm⟩
    · rw [abs_of_nonpos hw0] at hw_gt
      refine ⟨⟨-r, ⟨le_rfl, by linarith⟩⟩, ?_⟩
      have heq : w - -r = -(-w - r) := by ring
      rw [heq, hf_sym.1, ← shiftSup1D_of_gt hf_sym hr hw_gt, shiftSup1D_even hf_sym]

private lemma shiftSup1D_nonneg {f₀ : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf_sym : IsSymmetricNonincreasing1D f₀) {r : ℝ} (hr : 0 ≤ r) (w : ℝ) :
    0 ≤ shiftSup1D f₀ r w := by
  obtain ⟨t, ht⟩ := shiftSup1D_attained hf_sym hr w
  rw [← ht]
  exact hf_nonneg _

private lemma shiftSup1D_le_zero {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    {r : ℝ} (hr : 0 ≤ r) (w : ℝ) :
    shiftSup1D f₀ r w ≤ f₀ 0 := by
  obtain ⟨t, ht⟩ := shiftSup1D_attained hf_sym hr w
  rw [← ht]
  exact hf_sym.le_zero _

private lemma iSup_productDensity_lpBall_top (d : ℕ) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    {r : ℝ} (hr : 0 ≤ r) (w : Fin d → ℝ) :
    (⨆ x : lpBall d ⊤ 0 r, productDensity d f₀ (w - x.1)) =
      ∏ i : Fin d, shiftSup1D f₀ r (w i) := by
  have hne : Nonempty (lpBall d ⊤ 0 r) := ⟨⟨0, self_mem_lpBall hr⟩⟩
  have hbdd : BddAbove (Set.range fun x : lpBall d ⊤ 0 r => productDensity d f₀ (w - x.1)) :=
    ⟨productDensity d f₀ 0, by
      rintro _ ⟨x, rfl⟩
      exact isMaximizedAtZero_productDensity d hf_nonneg hf_sym _⟩
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · rw [productDensity_def]
    have h_step : ∀ i : Fin d, f₀ (w i - x.1 i) ≤ shiftSup1D f₀ r (w i) := by
      intro i
      have hxi : x.1 i ∈ Set.Icc (-r) r := by
        have hx := x.2
        rw [mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hr] at hx
        exact abs_le.mp (hx i)
      have hbdd_i : BddAbove (Set.range fun t : Set.Icc (-r) r => f₀ (w i - t.1)) :=
        ⟨f₀ 0, by rintro _ ⟨t, rfl⟩; exact hf_sym.le_zero _⟩
      exact le_ciSup hbdd_i ⟨x.1 i, hxi⟩
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (h_step a) ih
        (Finset.prod_nonneg fun i _ => hf_nonneg _)
        ((hf_nonneg _).trans (h_step a))
  · choose t ht_eq using fun i : Fin d => shiftSup1D_attained hf_sym hr (w i)
    let xStar : Fin d → ℝ := fun i => (t i).1
    have hxStar_mem : xStar ∈ lpBall d ⊤ 0 r := by
      rw [mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hr]
      intro i
      exact abs_le.mpr (t i).2
    have hatt : productDensity d f₀ (w - xStar) = ∏ i : Fin d, shiftSup1D f₀ r (w i) := by
      rw [productDensity_def]
      exact Finset.prod_congr rfl fun i _ => ht_eq i
    rw [← hatt]
    exact le_ciSup hbdd ⟨xStar, hxStar_mem⟩

/-! ### 2. One-Dimensional Integrals of the Interval Supremum -/

private lemma integral_Ioi_zero_of_symm {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) :
    (∫ x in Set.Ioi (0 : ℝ), f₀ x) = 1 / 2 := by
  have h_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
  have h_compl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  rw [h_compl, hf_one] at h_split
  have h_neg : (∫ x in Set.Iic (0 : ℝ), f₀ x) = ∫ x in Set.Ioi (0 : ℝ), f₀ x := by
    have h_pre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext x; simp
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding f₀ (Set.Iic 0), h_pre, integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => hf_sym.1 x
  linarith

private lemma integrableOn_Ioi_r_shiftSup1D {f₀ : ℝ → ℝ}
    (hf_sym : IsSymmetricNonincreasing1D f₀) (hf_int : Integrable f₀ volume)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (shiftSup1D f₀ r) (Set.Ioi r) := by
  have h_congr : IntegrableOn (fun w : ℝ => f₀ (w - r)) (Set.Ioi r) := by
    rw [← integrable_indicator_iff measurableSet_Ioi,
      ← (measurePreserving_add_right volume r).integrable_comp_emb
        (Homeomorph.addRight r).measurableEmbedding]
    refine (hf_int.indicator (measurableSet_Ioi (a := (0 : ℝ)))).congr
      (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [Function.comp_def, Homeomorph.coe_addRight]
    by_cases hu : 0 < u
    · have hur : u + r ∈ Set.Ioi r := by simpa using hu
      simp [Set.mem_Ioi.mpr hu, hur]
    · have hur : u + r ∉ Set.Ioi r := by simpa using hu
      simp [hu, hur]
  exact h_congr.congr_fun (fun w hw => (shiftSup1D_of_gt hf_sym hr hw).symm) measurableSet_Ioi

private lemma integral_Ioi_r_shiftSup1D {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    (∫ w in Set.Ioi r, shiftSup1D f₀ r w) = 1 / 2 := by
  have h_congr : (∫ w in Set.Ioi r, shiftSup1D f₀ r w) = ∫ w in Set.Ioi r, f₀ (w - r) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw => shiftSup1D_of_gt hf_sym hr hw
  rw [h_congr, ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self _ r]
  have h_ind : (∫ u : ℝ, (Set.Ioi r).indicator (fun w => f₀ (w - r)) (u + r)) =
      ∫ u in Set.Ioi (0 : ℝ), f₀ u := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · have hur : u + r ∈ Set.Ioi r := by simpa using hu
      simp [Set.mem_Ioi.mpr hu, hur]
    · have hur : u + r ∉ Set.Ioi r := by simpa using hu
      simp [hu, hur]
  rw [h_ind, integral_Ioi_zero_of_symm hf_sym hf_int hf_one]

private lemma integrableOn_Ioi_zero_shiftSup1D {f₀ : ℝ → ℝ}
    (hf_sym : IsSymmetricNonincreasing1D f₀) (hf_int : Integrable f₀ volume)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (shiftSup1D f₀ r) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact integrableOn_Ioi_r_shiftSup1D hf_sym hf_int le_rfl
  · have h_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r :=
      (Set.Ioc_union_Ioi_eq_Ioi hr_pos.le).symm
    rw [h_union]
    refine IntegrableOn.union ?_ (integrableOn_Ioi_r_shiftSup1D hf_sym hf_int hr)
    have h_const : IntegrableOn (fun _ : ℝ => f₀ 0) (Set.Ioc 0 r) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine h_const.congr_fun (fun w hw => ?_) measurableSet_Ioc
    have habs : |w| ≤ r := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    exact (shiftSup1D_of_abs_le hf_sym habs).symm

private lemma integral_Ioi_zero_shiftSup1D {f₀ : ℝ → ℝ}
    (hf_sym : IsSymmetricNonincreasing1D f₀) (hf_int : Integrable f₀ volume)
    (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    (∫ w in Set.Ioi (0 : ℝ), shiftSup1D f₀ r w) = r * f₀ 0 + 1 / 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [integral_Ioi_r_shiftSup1D hf_sym hf_int hf_one le_rfl]
  · have h_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r :=
      (Set.Ioc_union_Ioi_eq_Ioi hr_pos.le).symm
    have h_disj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) := Set.Ioc_disjoint_Ioi_same
    have h_int1 : IntegrableOn (shiftSup1D f₀ r) (Set.Ioc 0 r) :=
      (integrableOn_Ioi_zero_shiftSup1D hf_sym hf_int hr).mono_set Set.Ioc_subset_Ioi_self
    have h_int2 : IntegrableOn (shiftSup1D f₀ r) (Set.Ioi r) :=
      integrableOn_Ioi_r_shiftSup1D hf_sym hf_int hr
    rw [h_union, setIntegral_union h_disj measurableSet_Ioi h_int1 h_int2,
      integral_Ioi_r_shiftSup1D hf_sym hf_int hf_one hr]
    have h_congr : (∫ w in Set.Ioc 0 r, shiftSup1D f₀ r w) = ∫ _ in Set.Ioc (0 : ℝ) r, f₀ 0 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
      exact shiftSup1D_of_abs_le hf_sym (abs_le.mpr ⟨by linarith [hw.1], hw.2⟩)
    rw [h_congr, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hr, smul_eq_mul]

private lemma integrable_shiftSup1D {f₀ : ℝ → ℝ} (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (shiftSup1D f₀ r) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ (integrableOn_Ioi_zero_shiftSup1D hf_sym hf_int hr)
  have h_pre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
    ext x; simp
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding, h_pre, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_zero_shiftSup1D hf_sym hf_int hr).congr_fun
    (fun w _ => (shiftSup1D_even hf_sym r w).symm) measurableSet_Ioi

/-- Global integrability of the $L_\infty$-ball supremum of a symmetric unimodal product density. -/
theorem integrable_iSup_productDensity_lpBall_top (d : ℕ) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun w => ⨆ x : lpBall d ⊤ 0 r, productDensity d f₀ (w - x.1)) volume := by
  simp_rw [iSup_productDensity_lpBall_top d hf_nonneg hf_sym hr]
  have hpi_eq : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
  rw [hpi_eq]
  exact Integrable.fintype_prod fun _ : Fin d => integrable_shiftSup1D hf_sym hf_int hr

/-- Global measurability of the $L_\infty$-ball supremum of a symmetric unimodal product density. -/
theorem measurable_iSup_productDensity_lpBall_top (d : ℕ) {f₀ : ℝ → ℝ}
    (hf_meas : Measurable f₀) (hf_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf_sym : IsSymmetricNonincreasing1D f₀) {r : ℝ} (hr : 0 ≤ r) :
    Measurable (fun w => ⨆ x : lpBall d ⊤ 0 r, productDensity d f₀ (w - x.1)) := by
  simp_rw [iSup_productDensity_lpBall_top d hf_nonneg hf_sym hr]
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  have h_eq : (fun w : Fin d → ℝ => shiftSup1D f₀ r (w i)) =
      fun w => if |w i| ≤ r then f₀ 0 else f₀ (|w i| - r) := by
    ext w
    split_ifs with hwi
    · exact shiftSup1D_of_abs_le hf_sym hwi
    · push Not at hwi
      rcases le_total 0 (w i) with hw0 | hw0
      · rw [abs_of_nonneg hw0] at hwi ⊢
        exact shiftSup1D_of_gt hf_sym hr hwi
      · rw [abs_of_nonpos hw0] at hwi ⊢
        rw [← shiftSup1D_even hf_sym r (w i)]
        exact shiftSup1D_of_gt hf_sym hr hwi
  rw [h_eq]
  have habs : Measurable (fun w : Fin d → ℝ => |w i|) := (measurable_pi_apply i).norm
  exact Measurable.ite (measurableSet_le habs measurable_const)
    measurable_const (hf_meas.comp (habs.sub measurable_const))

/-! ### 3. Dimensional Recurrence and Closed Form for $h(d, \infty, f, r)$ (Appendix C) -/

private lemma posOctantBallLeakageIntegral_one_top {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    posOctantBallLeakageIntegral 1 ⊤ (productDensity 1 f₀) r = 1 / 2 := by
  rw [posOctantBallLeakageIntegral_def]
  simp_rw [iSup_productDensity_lpBall_top 1 hf_nonneg hf_sym hr, Fin.prod_univ_one]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have h_pre : e ⁻¹' Set.Ioi r = (lpBall 1 ⊤ 0 r)ᶜ ∩ positiveOctant 1 := by
    ext w
    simp only [e, MeasurableEquiv.funUnique_apply, mem_preimage, mem_Ioi, mem_inter_iff,
      mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hr, Fin.forall_fin_one,
      mem_positiveOctant_iff, not_le]
    refine ⟨fun hw => ⟨lt_of_lt_of_le hw (le_abs_self _), hr.trans hw.le⟩, fun ⟨h1, h2⟩ => ?_⟩
    rwa [abs_of_nonneg h2] at h1
  have h_fun : (fun w : Fin 1 → ℝ => shiftSup1D f₀ r (w 0)) =
      fun w => shiftSup1D f₀ r (e w) := rfl
  rw [h_fun, ← h_pre, he.setIntegral_preimage_emb e.measurableEmbedding (shiftSup1D f₀ r)
    (Set.Ioi r), integral_Ioi_r_shiftSup1D hf_sym hf_int hf_one hr]

/-- Base case $d = 1$: $h(1, \infty, f, r) = 1$. -/
theorem ballLeakageIntegral_one_top_productDensity {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    ballLeakageIntegral 1 ⊤ (productDensity 1 f₀) r = 1 := by
  rw [ballLeakageIntegral_eq_two_pow_mul_posOctant 1 ⊤ r
      (isCoordSignInvariant_productDensity 1 hf_sym.1)
      (integrable_iSup_productDensity_lpBall_top 1 hf_nonneg hf_sym hf_int hr).integrableOn,
    posOctantBallLeakageIntegral_one_top hf_nonneg hf_sym hf_int hf_one hr]
  norm_num

private lemma posOctantBallLeakageIntegral_succ_top {d : ℕ} (_hd : 1 ≤ d) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    posOctantBallLeakageIntegral (d + 1) ⊤ (productDensity (d + 1) f₀) r =
      (r * f₀ 0 + 1 / 2) * posOctantBallLeakageIntegral d ⊤ (productDensity d f₀) r +
        (1 / 2) * (r * f₀ 0) ^ d := by
  rw [posOctantBallLeakageIntegral_def]
  simp_rw [iSup_productDensity_lpBall_top (d + 1) hf_nonneg hf_sym hr]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have he1 : ∀ w : Fin (d + 1) → ℝ, (e w).1 = w 0 := fun _ => rfl
  have he2 : ∀ (w : Fin (d + 1) → ℝ) (j : Fin d), (e w).2 j = w j.succ := fun _ _ => rfl
  let A : Set (ℝ × (Fin d → ℝ)) := Set.Ici 0 ×ˢ ((lpBall d ⊤ 0 r)ᶜ ∩ positiveOctant d)
  let B : Set (ℝ × (Fin d → ℝ)) := Set.Ioi r ×ˢ (lpBall d ⊤ 0 r ∩ positiveOctant d)
  have h_pre : e ⁻¹' (A ∪ B) = (lpBall (d + 1) ⊤ 0 r)ᶜ ∩ positiveOctant (d + 1) := by
    ext w
    simp only [A, B, mem_preimage, mem_union, mem_prod, mem_Ici, mem_Ioi, mem_inter_iff,
      mem_compl_iff, mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hr, mem_positiveOctant_iff,
      not_forall, not_le, he1, he2]
    constructor
    · rintro (⟨ht0, ⟨j, hjr⟩, hw'0⟩ | ⟨htr, hw'r, hw'0⟩)
      · exact ⟨⟨j.succ, hjr⟩, Fin.cases ht0 hw'0⟩
      · exact ⟨⟨0, lt_of_lt_of_le htr (le_abs_self _)⟩, Fin.cases (hr.trans htr.le) hw'0⟩
    · rintro ⟨⟨i, hir⟩, hw0⟩
      have ht0 : 0 ≤ w 0 := hw0 0
      have hw'0 : ∀ j : Fin d, 0 ≤ w j.succ := fun j => hw0 j.succ
      by_cases hw'_in : ∀ j : Fin d, |w j.succ| ≤ r
      · right
        refine ⟨?_, hw'_in, hw'0⟩
        refine Fin.cases ?_ (fun j h => absurd (hw'_in j) (not_le.mpr h)) i hir
        intro h0
        rwa [abs_of_nonneg ht0] at h0
      · left
        push Not at hw'_in
        exact ⟨ht0, hw'_in, hw'0⟩
  have hA_meas : MeasurableSet A :=
    measurableSet_Ici.prod
      ((measurableSet_lpBall d ⊤ 0 r).compl.inter (measurableSet_positiveOctant d))
  have hB_meas : MeasurableSet B :=
    measurableSet_Ioi.prod ((measurableSet_lpBall d ⊤ 0 r).inter (measurableSet_positiveOctant d))
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨t, w'⟩ ⟨_, hw'1, _⟩ ⟨_, hw'2, _⟩
    exact hw'1 hw'2
  let gProd : ℝ × (Fin d → ℝ) → ℝ :=
    fun p => shiftSup1D f₀ r p.1 * ∏ j : Fin d, shiftSup1D f₀ r (p.2 j)
  have h_tail_int : Integrable (fun w' : Fin d → ℝ => ∏ j : Fin d, shiftSup1D f₀ r (w' j))
      volume := by
    have hpi_eq : (volume : Measure (Fin d → ℝ)) =
        Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
    rw [hpi_eq]
    exact Integrable.fintype_prod fun _ : Fin d => integrable_shiftSup1D hf_sym hf_int hr
  have hgProd_int : Integrable gProd (volume.prod volume) :=
    (integrable_shiftSup1D hf_sym hf_int hr).mul_prod h_tail_int
  have h_comp : ∀ w : Fin (d + 1) → ℝ,
      (∏ i : Fin (d + 1), shiftSup1D f₀ r (w i)) = gProd (e w) := by
    intro w
    dsimp [gProd]
    rw [Fin.prod_univ_succ, he1]
    simp_rw [he2]
  simp_rw [h_comp]
  rw [← h_pre, he.setIntegral_preimage_emb e.measurableEmbedding gProd (A ∪ B),
    setIntegral_union hAB_disj hB_meas hgProd_int.integrableOn hgProd_int.integrableOn]
  have hA_ae : A =ᵐ[volume.prod volume]
      Set.Ioi (0 : ℝ) ×ˢ ((lpBall d ⊤ 0 r)ᶜ ∩ positiveOctant d) := by
    rw [ae_eq_set]
    have hdiff1 : A \ (Set.Ioi (0 : ℝ) ×ˢ ((lpBall d ⊤ 0 r)ᶜ ∩ positiveOctant d)) ⊆
        ({0} : Set ℝ) ×ˢ Set.univ := by
      rintro ⟨t, w'⟩ ⟨⟨ht0, hw'⟩, hnot⟩
      refine ⟨?_, trivial⟩
      simp only [mem_prod, mem_Ioi, not_and] at hnot
      have ht_le : t ≤ 0 := not_lt.mp fun h => hnot h hw'
      exact le_antisymm ht_le ht0
    have hdiff2 : (Set.Ioi (0 : ℝ) ×ˢ ((lpBall d ⊤ 0 r)ᶜ ∩ positiveOctant d)) \ A = ∅ := by
      ext ⟨t, w'⟩
      simp only [A, mem_sdiff, mem_prod, mem_Ioi, mem_Ici, not_and, mem_empty_iff_false, iff_false]
      rintro ⟨ht, hw'⟩ hnot
      exact absurd ht.le (hnot · hw')
    refine ⟨measure_mono_null hdiff1 ?_, by simp [hdiff2]⟩
    rw [Measure.prod_prod]
    simp
  have h_intA : (∫ p in A, gProd p ∂(volume.prod volume)) =
      (r * f₀ 0 + 1 / 2) * posOctantBallLeakageIntegral d ⊤ (productDensity d f₀) r := by
    rw [setIntegral_congr_set hA_ae]
    dsimp only [gProd]
    rw [MeasureTheory.setIntegral_prod_mul (shiftSup1D f₀ r)
      (fun w' : Fin d → ℝ => ∏ j : Fin d, shiftSup1D f₀ r (w' j)),
      integral_Ioi_zero_shiftSup1D hf_sym hf_int hf_one hr, posOctantBallLeakageIntegral_def]
    simp_rw [iSup_productDensity_lpBall_top d hf_nonneg hf_sym hr]
  have h_box : lpBall d ⊤ 0 r ∩ positiveOctant d =
      Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => r) := by
    ext w'
    simp only [mem_inter_iff, mem_lpBall_iff, sub_zero, lpNorm_top_le_iff hr,
      mem_positiveOctant_iff, mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h2, fun j => (abs_le.mp (h1 j)).2⟩,
      fun ⟨h1, h2⟩ => ⟨fun j => abs_le.mpr ⟨by linarith [h1 j], h2 j⟩, h1⟩⟩
  have h_intB : (∫ p in B, gProd p ∂(volume.prod volume)) = (1 / 2) * (r * f₀ 0) ^ d := by
    dsimp only [gProd, B]
    rw [MeasureTheory.setIntegral_prod_mul (shiftSup1D f₀ r)
      (fun w' : Fin d → ℝ => ∏ j : Fin d, shiftSup1D f₀ r (w' j)),
      integral_Ioi_r_shiftSup1D hf_sym hf_int hf_one hr, h_box]
    have h_const : (∫ w' in Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => r),
        ∏ j : Fin d, shiftSup1D f₀ r (w' j)) =
        ∫ _ in Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => r), (f₀ 0) ^ d := by
      refine setIntegral_congr_fun measurableSet_Icc fun w' hw' => ?_
      have h_each : ∀ j : Fin d, shiftSup1D f₀ r (w' j) = f₀ 0 := fun j =>
        shiftSup1D_of_abs_le hf_sym (abs_le.mpr ⟨by linarith [hw'.1 j], hw'.2 j⟩)
      simp [h_each]
    have h_vol : volume.real (Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => r)) = r ^ d := by
      have hset_pi : Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => r) =
          Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) r) := by
        ext w'; simp
      have hpi_eq : (volume : Measure (Fin d → ℝ)) =
          Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi.symm
      rw [Measure.real, hset_pi, hpi_eq, Measure.pi_pi]
      simp [Real.volume_Icc, hr]
    rw [h_const, setIntegral_const, h_vol, smul_eq_mul, mul_pow, mul_comm (r ^ d)]
  rw [h_intA, h_intB]

/-- Dimensional recurrence for the $L_\infty$ outer-ball leakage integral:
$h(d + 1, \infty, f, r) = (1 + 2 r f_0(0))\,h(d, \infty, f, r) + (2 r f_0(0))^d$ for $d \ge 1$. -/
theorem ballLeakageIntegral_succ_top_productDensity {d : ℕ} (hd : 1 ≤ d) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    ballLeakageIntegral (d + 1) ⊤ (productDensity (d + 1) f₀) r =
      (1 + 2 * r * f₀ 0) * ballLeakageIntegral d ⊤ (productDensity d f₀) r +
        (2 * r * f₀ 0) ^ d := by
  rw [ballLeakageIntegral_eq_two_pow_mul_posOctant (d + 1) ⊤ r
      (isCoordSignInvariant_productDensity (d + 1) hf_sym.1)
      (integrable_iSup_productDensity_lpBall_top (d + 1) hf_nonneg hf_sym hf_int hr).integrableOn,
    ballLeakageIntegral_eq_two_pow_mul_posOctant d ⊤ r
      (isCoordSignInvariant_productDensity d hf_sym.1)
      (integrable_iSup_productDensity_lpBall_top d hf_nonneg hf_sym hf_int hr).integrableOn,
    posOctantBallLeakageIntegral_succ_top hd hf_nonneg hf_sym hf_int hf_one hr]
  rw [pow_succ', mul_pow]
  ring

/-- Closed-form $L_\infty$ outer-ball leakage integral for $d \ge 1$:
$h(d, \infty, f, r) = (1 + 2 r f_0(0))^d - (2 r f_0(0))^d$. -/
theorem ballLeakageIntegral_top_productDensity {d : ℕ} (hd : 1 ≤ d) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    ballLeakageIntegral d ⊤ (productDensity d f₀) r =
      (1 + 2 * r * f₀ 0) ^ d - (2 * r * f₀ 0) ^ d := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [ballLeakageIntegral_one_top_productDensity hf_nonneg hf_sym hf_int hf_one hr]
    ring
  | succ k hk ih =>
    rw [ballLeakageIntegral_succ_top_productDensity hk hf_nonneg hf_sym hf_int hf_one hr, ih]
    rw [pow_succ' (1 + 2 * r * f₀ 0) k, pow_succ' (2 * r * f₀ 0) k]
    ring

/-- Per-step $L_\infty$ leakage sum identity:
$f(0) V_\infty(d, r) + h(d, \infty, f, r) = (1 + 2 r f_0(0))^d$. -/
theorem linfStepTerm_eq {d : ℕ} (hd : 1 ≤ d) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    productDensity d f₀ 0 * lpBallVolume d ⊤ r +
        ballLeakageIntegral d ⊤ (productDensity d f₀) r =
      (1 + 2 * r * f₀ 0) ^ d := by
  rw [productDensity_zero, lpBallVolume_top_eq d hr,
    ballLeakageIntegral_top_productDensity hd hf_nonneg hf_sym hf_int hf_one hr, ← mul_pow]
  ring

/-- Per-step logarithmic bound in Theorem 6 (`main.tex:443-448`):
$\log\bigl(f(0) V_\infty(d, r) + h(d, \infty, f, r)\bigr) = d \log(1 + 2 r f_0(0))$. -/
theorem log_linfStepTerm_eq {d : ℕ} (hd : 1 ≤ d) {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (productDensity d f₀ 0 * lpBallVolume d ⊤ r +
        ballLeakageIntegral d ⊤ (productDensity d f₀) r) =
      (d : ℝ) * Real.log (1 + 2 * r * f₀ 0) := by
  have hpos : 0 < 1 + 2 * r * f₀ 0 := by
    have : 0 ≤ 2 * r * f₀ 0 := mul_nonneg (mul_nonneg zero_le_two hr) (hf_nonneg 0)
    linarith
  rw [linfStepTerm_eq hd hf_nonneg hf_sym hf_int hf_one hr, Real.log_pow]

/-! ### 4. Symmetric Uniform Density and Optimality under Bounded Variance (Theorem 7) -/

/-- Symmetric uniform probability density on $[-\sigma \sqrt{3}, \sigma \sqrt{3}]$ with variance
$\sigma^2$: $f^\star(x) = (2 \sigma \sqrt{3})^{-1}$ for $|x| \le \sigma \sqrt{3}$ and $0$
otherwise. -/
@[expose] noncomputable def uniformSymmetricDensity (σ : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ σ * Real.sqrt 3 then (2 * σ * Real.sqrt 3)⁻¹ else 0

theorem uniformSymmetricDensity_def (σ : ℝ) (x : ℝ) :
    uniformSymmetricDensity σ x =
      if |x| ≤ σ * Real.sqrt 3 then (2 * σ * Real.sqrt 3)⁻¹ else 0 :=
  rfl

@[simp]
theorem uniformSymmetricDensity_apply (σ : ℝ) (x : ℝ) :
    uniformSymmetricDensity σ x =
      if |x| ≤ σ * Real.sqrt 3 then (2 * σ * Real.sqrt 3)⁻¹ else 0 :=
  rfl

/-- `uniformSymmetricDensity σ` agrees Lebesgue-a.e. with
`TauCeti.Probability.uniformPDFReal (-(σ * Real.sqrt 3)) (σ * Real.sqrt 3)`. -/
theorem uniformSymmetricDensity_ae_eq_uniformPDFReal (σ : ℝ) :
    uniformSymmetricDensity σ =ᵐ[volume]
      TauCeti.Probability.uniformPDFReal (-(σ * Real.sqrt 3)) (σ * Real.sqrt 3) := by
  let a : ℝ := σ * Real.sqrt 3
  have h_diff : ∀ x : ℝ, x ≠ -a →
      uniformSymmetricDensity σ x = TauCeti.Probability.uniformPDFReal (-a) a x := by
    intro x hx
    by_cases hmem : x ∈ Set.Ioc (-a) a
    · have habs : |x| ≤ a := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
      rw [uniformSymmetricDensity_def, ite_eq_left_iff.mpr (fun h => absurd habs h),
        TauCeti.Probability.uniformPDFReal_of_mem hmem]
      congr 1
      dsimp [a]
      ring
    · have habs : ¬ |x| ≤ a := by
        rw [abs_le]
        intro h
        exact hmem ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩
      rw [uniformSymmetricDensity_def, ite_eq_right_iff.mpr (fun h => absurd h habs),
        TauCeti.Probability.uniformPDFReal_of_notMem hmem]
  have h_null : volume ({-a} : Set ℝ) = 0 := Real.volume_singleton
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr h_null) fun x hx => ?_
  exact h_diff x (Set.mem_singleton_iff.not.mp hx)

theorem uniformSymmetricDensity_zero {σ : ℝ} (hσ : 0 < σ) :
    uniformSymmetricDensity σ 0 = (2 * Real.sqrt 3 * σ)⁻¹ := by
  have h0 : |(0 : ℝ)| ≤ σ * Real.sqrt 3 := by
    rw [abs_zero]
    exact mul_nonneg hσ.le (Real.sqrt_nonneg 3)
  rw [uniformSymmetricDensity_def, ite_eq_left_iff.mpr fun h => absurd h0 h]
  ring

theorem uniformSymmetricDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ uniformSymmetricDensity σ x := by
  rw [uniformSymmetricDensity_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem measurable_uniformSymmetricDensity (σ : ℝ) :
    Measurable (uniformSymmetricDensity σ) := by
  change Measurable fun x : ℝ => if |x| ≤ σ * Real.sqrt 3 then (2 * σ * Real.sqrt 3)⁻¹ else 0
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const measurable_const

theorem isSymmetricNonincreasing1D_uniformSymmetricDensity {σ : ℝ} (hσ : 0 < σ) :
    IsSymmetricNonincreasing1D (uniformSymmetricDensity σ) := by
  refine ⟨fun x => by simp, fun x hx y hy hxy => ?_⟩
  simp only [uniformSymmetricDensity_def, abs_of_nonneg (Set.mem_Ici.mp hx),
    abs_of_nonneg (Set.mem_Ici.mp hy)]
  by_cases h1 : x ≤ σ * Real.sqrt 3 <;> by_cases h2 : y ≤ σ * Real.sqrt 3
  · simp [h1, h2]
  · simp [h1, h2, hσ.le]
  · exact absurd (hxy.trans h2) h1
  · simp [h1, h2]

theorem integral_uniformSymmetricDensity {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, uniformSymmetricDensity σ x) = 1 := by
  let a : ℝ := σ * Real.sqrt 3
  have ha : 0 < a := mul_pos hσ (Real.sqrt_pos.mpr (by norm_num))
  have h_eq : uniformSymmetricDensity σ =
      (Set.Icc (-a) a).indicator fun _ => (2 * a)⁻¹ := by
    ext x
    simp only [uniformSymmetricDensity_def, a, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> ring_nf
  rw [h_eq, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_inv_cancel₀ (by positivity)]

theorem integrable_uniformSymmetricDensity (σ : ℝ) :
    Integrable (uniformSymmetricDensity σ) volume := by
  let a : ℝ := σ * Real.sqrt 3
  have h_eq : uniformSymmetricDensity σ =
      (Set.Icc (-a) a).indicator fun _ => (2 * a)⁻¹ := by
    ext x
    simp only [uniformSymmetricDensity_def, a, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> ring_nf
  rw [h_eq]
  exact (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc

theorem integrable_sq_mul_uniformSymmetricDensity (σ : ℝ) :
    Integrable (fun x : ℝ => x ^ 2 * uniformSymmetricDensity σ x) volume := by
  let a : ℝ := σ * Real.sqrt 3
  have h_eq : (fun x : ℝ => x ^ 2 * uniformSymmetricDensity σ x) =
      (Set.Icc (-a) a).indicator fun x => x ^ 2 * (2 * a)⁻¹ := by
    ext x
    simp only [uniformSymmetricDensity_def, a, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> ring_nf
  rw [h_eq]
  exact ((continuous_pow 2 |>.mul continuous_const).integrableOn_Icc).integrable_indicator
    measurableSet_Icc

theorem integral_sq_mul_uniformSymmetricDensity {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, x ^ 2 * uniformSymmetricDensity σ x) = σ ^ 2 := by
  let a : ℝ := σ * Real.sqrt 3
  have ha : 0 < a := mul_pos hσ (Real.sqrt_pos.mpr (by norm_num))
  have ha_sq : a ^ 2 = 3 * σ ^ 2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h_eq : (fun x : ℝ => x ^ 2 * uniformSymmetricDensity σ x) =
      (Set.Icc (-a) a).indicator fun x => x ^ 2 * (2 * a)⁻¹ := by
    ext x
    simp only [uniformSymmetricDensity_def, a, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> ring_nf
  rw [h_eq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp [ha_ne]
  linarith [ha_sq]

/-- **Theorem 7 (density-at-zero lower bound, `main.tex:453-461`, Appendix D)**: any symmetric
unimodal probability density $f_0$ on $\mathbb{R}$ with
$\int_{\mathbb{R}} x^2 f_0(x)\,dx \le \sigma^2$ ($\sigma > 0$) satisfies
$f_0(0) \ge (2 \sqrt{3}\,\sigma)^{-1}$. -/
theorem opt_noise_zero_density_ge {f₀ : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hf_nonneg : ∀ x, 0 ≤ f₀ x) (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1)
    (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_var_int : Integrable (fun x : ℝ => x ^ 2 * f₀ x) volume)
    (hf_var : (∫ x : ℝ, x ^ 2 * f₀ x) ≤ σ ^ 2) :
    (2 * Real.sqrt 3 * σ)⁻¹ ≤ f₀ 0 := by
  let M : ℝ := f₀ 0
  have hM_pos : 0 < M := by
    by_contra! hM
    have hf0_zero : f₀ = 0 := by
      ext x
      exact le_antisymm ((hf_sym.le_zero x).trans hM) (hf_nonneg x)
    rw [hf0_zero] at hf_one
    simp at hf_one
  let σ₀ : ℝ := (2 * Real.sqrt 3 * M)⁻¹
  have hσ₀ : 0 < σ₀ := inv_pos.mpr (by positivity)
  let g : ℝ → ℝ := uniformSymmetricDensity σ₀
  have h_rad : σ₀ * Real.sqrt 3 = (2 * M)⁻¹ := by
    dsimp [σ₀]
    field_simp
  have h_ptwise : ∀ x : ℝ, ((2 * M)⁻¹) ^ 2 * (f₀ x - g x) ≤ x ^ 2 * (f₀ x - g x) := by
    intro x
    by_cases hx : |x| ≤ σ₀ * Real.sqrt 3
    · have hgx : g x = M := by
        simp only [g, uniformSymmetricDensity_def, hx, ↓reduceIte, σ₀]
        field_simp
      have hx_abs : |x| ≤ (2 * M)⁻¹ := h_rad ▸ hx
      have hx_sq : x ^ 2 ≤ ((2 * M)⁻¹) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      have hdiff : 0 ≤ g x - f₀ x := sub_nonneg.mpr (hgx ▸ hf_sym.le_zero x)
      have hmul := mul_le_mul_of_nonneg_right hx_sq hdiff
      linarith
    · have hgx : g x = 0 := by
        simp [g, hx]
      have hx_gt : (2 * M)⁻¹ < |x| := h_rad ▸ lt_of_not_ge hx
      have hx_sq : ((2 * M)⁻¹) ^ 2 ≤ x ^ 2 := by
        conv_rhs => rw [← sq_abs]
        exact pow_le_pow_left₀ (by positivity) hx_gt.le 2
      rw [hgx, sub_zero]
      exact mul_le_mul_of_nonneg_right hx_sq (hf_nonneg x)
  have h_lhs_int : Integrable (fun x : ℝ => ((2 * M)⁻¹) ^ 2 * (f₀ x - g x)) volume :=
    (hf_int.sub (integrable_uniformSymmetricDensity σ₀)).const_mul _
  have h_rhs_int : Integrable (fun x : ℝ => x ^ 2 * (f₀ x - g x)) volume := by
    have h_eq : (fun x : ℝ => x ^ 2 * (f₀ x - g x)) =
        fun x => x ^ 2 * f₀ x - x ^ 2 * g x := by
      ext x; ring
    rw [h_eq]
    exact hf_var_int.sub (integrable_sq_mul_uniformSymmetricDensity σ₀)
  have h_int_mono := MeasureTheory.integral_mono h_lhs_int h_rhs_int h_ptwise
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hf_int (integrable_uniformSymmetricDensity σ₀),
    hf_one, integral_uniformSymmetricDensity hσ₀, sub_self, mul_zero] at h_int_mono
  have h_rhs_eq : (∫ x : ℝ, x ^ 2 * (f₀ x - g x)) =
      (∫ x : ℝ, x ^ 2 * f₀ x) - σ₀ ^ 2 := by
    have h_eq : (fun x : ℝ => x ^ 2 * (f₀ x - g x)) =
        fun x => x ^ 2 * f₀ x - x ^ 2 * g x := by
      ext x; ring
    rw [h_eq, MeasureTheory.integral_sub hf_var_int (integrable_sq_mul_uniformSymmetricDensity σ₀),
      integral_sq_mul_uniformSymmetricDensity hσ₀]
  rw [h_rhs_eq] at h_int_mono
  have h_inv : (2 * Real.sqrt 3 * M)⁻¹ ≤ σ := by
    have hsq : σ₀ ^ 2 ≤ σ ^ 2 := (sub_nonneg.mp h_int_mono).trans hf_var
    nlinarith [sq_nonneg (σ - σ₀)]
  have h_mul : 1 ≤ σ * (2 * Real.sqrt 3 * M) :=
    (inv_le_iff_one_le_mul₀ (by positivity)).mp h_inv
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)

/-- **Theorem 7 (optimality of uniform noise for the $L_\infty$ generalization bound,
`main.tex:453-461`)**: $\mathcal{U}(-\sigma \sqrt{3}, \sigma \sqrt{3})$ minimizes the per-step
$L_\infty$ bound $d \log(1 + 2 r f_0(0))$ over all symmetric unimodal densities with variance at
most $\sigma^2$. -/
theorem opt_noise_minimizes_linfBound {d : ℕ} {f₀ : ℝ → ℝ} {σ r : ℝ}
    (hσ : 0 < σ) (hr : 0 ≤ r) (hf_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf_int : Integrable f₀ volume) (hf_one : ∫ x, f₀ x = 1)
    (hf_sym : IsSymmetricNonincreasing1D f₀)
    (hf_var_int : Integrable (fun x : ℝ => x ^ 2 * f₀ x) volume)
    (hf_var : (∫ x : ℝ, x ^ 2 * f₀ x) ≤ σ ^ 2) :
    (d : ℝ) * Real.log (1 + 2 * r * uniformSymmetricDensity σ 0) ≤
      (d : ℝ) * Real.log (1 + 2 * r * f₀ 0) := by
  have h0 : uniformSymmetricDensity σ 0 ≤ f₀ 0 := by
    rw [uniformSymmetricDensity_zero hσ]
    exact opt_noise_zero_density_ge hσ hf_nonneg hf_int hf_one hf_sym hf_var_int hf_var
  have hpos : 0 < 1 + 2 * r * uniformSymmetricDensity σ 0 := by
    have : 0 ≤ 2 * r * uniformSymmetricDensity σ 0 :=
      mul_nonneg (mul_nonneg zero_le_two hr) (uniformSymmetricDensity_nonneg hσ 0)
    linarith
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) (Nat.cast_nonneg d)
  nlinarith

attribute [nolint defsWithUnderscore] uniformSymmetricDensity

end Papers.arxiv_2302_14518

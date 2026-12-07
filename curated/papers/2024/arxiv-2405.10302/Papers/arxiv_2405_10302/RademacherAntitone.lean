module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration, Contraction, Half-Sample, and Antitone Dudley Bounds

Paper-local probabilistic and empirical-process tools built directly on `Mathlib`, `TauCeti`,
and `PaperLib`:

- One-sided Hoeffding tail bounds and one-sided/two-sided oscillation-based PAC Rademacher
  generalization inequalities for pointwise-separable classes.
- Half-sample population Rademacher inequalities $\mathcal{R}_m(\mathcal{F}) \le 2
  \mathcal{R}_{2m}(\mathcal{F})$ and coordinatewise Ledoux–Talagrand Lipschitz contraction.
- $O(M / \sqrt{m})$ Dudley entropy-integral Rademacher complexity bound for $1$-parameter
  antitone $[0, M]$-bounded classes (without logarithmic loss) and countable pointwise-dense
  subclass lemmas for weighted/unweighted threshold families.

## Main declarations

- `Papers.«arxiv-2405.10302».measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding`,
  `Papers.«arxiv-2405.10302».measureReal_integral_sub_empiricalExpectation_gt_le_hoeffding`,
  `Papers.«arxiv-2405.10302».measureReal_empiricalSupExcess_gt_two_mul_rad_add_le`,
  `Papers.«arxiv-2405.10302».measureReal_empiricalSupDiscrepancy_gt_two_mul_absRad_add_le_of_osc`.
- `Papers.«arxiv-2405.10302».populationRademacherComplexity_le_two_mul_double`,
  `Papers.«arxiv-2405.10302».absPopulationRademacherComplexity_le_two_mul_double`,
  `Papers.«arxiv-2405.10302».populationRademacherComplexity_comp_coord_lipschitz_le`.
- `Papers.«arxiv-2405.10302».absPopulationRademacherComplexity_antitone_le`,
  `Papers.«arxiv-2405.10302».hasCountablePointwiseDense_antitone_gt_mul`,
  `Papers.«arxiv-2405.10302».hasCountablePointwiseDense_antitone_ge_mul`.

## Source correspondence

Supports the empirical-process, concentration, and metric-entropy proofs across
`Appendix.tex:1-565` (for `DensityRatioWidth.lean`, `DensityRatioCoverage.lean`, and
`OptimalTransport.lean`).

See `README.md ## Formalization Notes` for formalization notes on the paper statements.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_10302

public section

/-! ### 1. One-Sided Hoeffding and Oscillation-Based PAC Generalization -/

section HoeffdingAndPAC

/-- One-sided upper Hoeffding tail inequality for empirical expectations of i.i.d. bounded
functions taking values in `[a, b]` a.s., parameterized by `exp (-t)`. -/
theorem measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hbdd : ∀ᵐ z ∂P, f z ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → α | (b - a) * √(t / (2 * (m : ℝ))) <
          empiricalExpectation x f - ∫ z, f z ∂P} ≤
      Real.exp (-t) := by
  let Pn : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hPae : f =ᵐ[P] fun _ ↦ a := hbdd.mono fun _ hz ↦ le_antisymm hz.2 hz.1
    have hint : ∫ z, f z ∂P = a := by
      rw [integral_congr_ae hPae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hPnae : ∀ᵐ x ∂Pn, ∀ i : Fin m, f (x i) = a := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq.symm ▸ hPae)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hnull : Pn {x : Fin m → α | (a - a) * √(t / (2 * (m : ℝ))) <
        empiricalExpectation x f - ∫ z, f z ∂P} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hPnae)
      by_contra hforall
      simp only [Set.mem_ofPred_eq, not_not] at hforall
      have heq : empiricalExpectation x f - ∫ z, f z ∂P = 0 := by
        rw [empiricalExpectation_def, Fintype.card_fin, hint]
        have hsum : ∑ i : Fin m, f (x i) = (m : ℝ) * a := by
          calc ∑ i : Fin m, f (x i) = ∑ _i : Fin m, a :=
                Finset.sum_congr rfl fun i _ ↦ hforall i
            _ = (m : ℝ) * a := by simp
        rw [hsum, inv_mul_cancel_left₀ hm_ne, sub_self]
      rw [Set.mem_ofPred_eq, sub_self, zero_mul, heq] at hx
      exact lt_irrefl 0 hx
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let Z : Fin m → (Fin m → α) → ℝ := fun i x ↦ f (x i)
    have hindep : iIndepFun Z Pn :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ P) (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ f)
        fun _ ↦ hf
    have hmap : ∀ i, Pn.map (fun x : Fin m → α ↦ x i) = P := fun i ↦
      (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
    have hZ_int : ∀ i, ∫ x', Z i x' ∂Pn = ∫ z, f z ∂P := fun i ↦ by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable, hmap i]
    let v : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
    have hsubG : ∀ i, HasSubgaussianMGF (fun x ↦ Z i x - Pn[Z i]) v Pn := fun i ↦
      hasSubgaussianMGF_of_mem_Icc ((hf.comp (measurable_pi_apply i)).aemeasurable)
        (ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hmap i).symm ▸ hbdd))
    have hindep_c : iIndepFun (fun i x ↦ Z i x - Pn[Z i]) Pn := by
      have hc := hindep.comp (fun _ (r : ℝ) ↦ r - ∫ z, f z ∂P) fun _ ↦
        measurable_id.sub measurable_const
      refine hc.congr fun i ↦ ae_of_all Pn fun x ↦ ?_
      simp [hZ_int i]
    let c : ℝ≥0 := ⟨((m : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
    have hmean_subG : HasSubgaussianMGF
        (fun x ↦ empiricalExpectation x f - ∫ z, f z ∂P)
        (c * ∑ _i : Fin m, v) Pn := by
      have hsum := HasSubgaussianMGF.sum_of_iIndepFun (X := fun i x ↦ Z i x - Pn[Z i])
        hindep_c (s := Finset.univ) fun i _ ↦ hsubG i
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      refine (hsum.const_mul (m : ℝ)⁻¹).congr (ae_of_all Pn fun x ↦ ?_)
      simp only [empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hZ_int, mul_sub]
      rw [inv_mul_cancel_left₀ hm_ne]
    let u : ℝ := (b - a) * √(t / (2 * (m : ℝ)))
    have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have htail := hmean_subG.measure_ge_le hu
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
    have hv_coe : ((c * ∑ _i : Fin m, v : ℝ≥0) : ℝ) = (b - a) ^ 2 / (4 * (m : ℝ)) := by
      have hv_r : (v : ℝ) = (b - a) ^ 2 / 4 := by
        dsimp [v]
        rw [div_pow, sq_abs]
        norm_num
      rw [NNReal.coe_mul, NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hv_r, show (c : ℝ) = ((m : ℝ)⁻¹) ^ 2 from rfl]
      field_simp [hm_ne]
    have hexp_eq : -u ^ 2 / (2 * ((c * ∑ _i : Fin m, v : ℝ≥0) : ℝ)) = -t := by
      rw [hv_coe]
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm_ne, hba_ne]
      ring
    rw [hexp_eq] at htail
    refine (measureReal_mono fun _ hx ↦ ?_).trans htail
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le

/-- One-sided lower Hoeffding tail inequality (`∫ f - empiricalExpectation x f`). -/
theorem measureReal_integral_sub_empiricalExpectation_gt_le_hoeffding {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (hab : a ≤ b)
    (hbdd : ∀ᵐ z ∂P, f z ∈ Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → α | (b - a) * √(t / (2 * (m : ℝ))) <
          ∫ z, f z ∂P - empiricalExpectation x f} ≤
      Real.exp (-t) := by
  have hneg_bdd : ∀ᵐ z ∂P, (-f) z ∈ Icc (-b) (-a) :=
    hbdd.mono fun z hz ↦ ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  have h := measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding hm hf.neg
    (neg_le_neg hab) hneg_bdd ht
  refine (measureReal_mono fun x hx ↦ ?_).trans h
  rw [Set.mem_ofPred_eq] at hx ⊢
  have heq1 : -a - -b = b - a := by ring
  have heq2 : empiricalExpectation x (-f) - ∫ z, (-f) z ∂P =
      ∫ z, f z ∂P - empiricalExpectation x f := by
    have hneg_emp : empiricalExpectation x (-f) = -empiricalExpectation x f := by
      simpa only [Pi.neg_def] using empiricalExpectation_neg x f
    have hneg_int : ∫ z, (-f) z ∂P = -∫ z, f z ∂P := by
      simpa only [Pi.neg_apply] using integral_neg f
    rw [hneg_emp, hneg_int]
    ring
  rw [heq1, heq2]
  exact hx

/-- One-sided PAC Rademacher excess bound under uniform magnitude bound `C` and pairwise
oscillation `B ≥ 0` for `HasCountablePointwiseDense 𝒢`, parameterized by `exp (-t)`. -/
theorem measureReal_empiricalSupExcess_gt_two_mul_rad_add_le {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {C : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C)
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ g ∈ 𝒢, ∀ a b : α, |g a - g b| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → α |
          2 * populationRademacherComplexity (Fin m) P 𝒢 + B * √(t / (2 * (m : ℝ))) <
            empiricalSupExcess P 𝒢 x} ≤
      Real.exp (-t) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · have hempty : {x : Fin m → α |
        2 * populationRademacherComplexity (Fin m) P ∅ + B * √(t / (2 * (m : ℝ))) <
          empiricalSupExcess P ∅ x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, populationRademacherComplexity_empty, mul_zero, zero_add,
        empiricalSupExcess_empty, mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hexcess0 : ∀ x : Fin m → α, empiricalSupExcess P 𝒢 x = 0 := fun x ↦ by
      have hint : ∀ g ∈ 𝒢, Integrable g P := fun g hg ↦
        Integrable.of_bound (hmeas g hg).aestronglyMeasurable C
          (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd g hg z))
      have hosc0 := abs_empiricalSupExcess_le_of_osc P hint le_rfl hosc x
      exact abs_nonpos_iff.mp hosc0
    have hrad_nn : 0 ≤ populationRademacherComplexity (Fin m) P 𝒢 := by
      rw [populationRademacherComplexity_def]
      exact integral_nonneg fun x ↦ empiricalRademacherComplexity_nonneg
        ⟨C, fun g hg i ↦ hbdd g hg (x i)⟩
    have hempty : {x : Fin m → α |
        2 * populationRademacherComplexity (Fin m) P 𝒢 + 0 * √(t / (2 * (m : ℝ))) <
          empiricalSupExcess P 𝒢 x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, hexcess0 x, zero_mul, add_zero, mem_empty_iff_false,
        iff_false, not_lt]
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hbdd g₀ hg₀ a₀)
    have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
    have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ C := fun g hg ↦ hbdd g (hsub hg)
    have hosc₀ : ∀ g ∈ 𝒢₀, ∀ a b : α, |g a - g b| ≤ B := fun g hg ↦ hosc g (hsub hg)
    have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦
      Integrable.of_bound (hm₀ g hg).aestronglyMeasurable C
        (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd₀ g hg z))
    have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin m) P hcnt hm₀ hC_nn hbd₀
    let u : ℝ := B * √(t / (2 * (m : ℝ)))
    have hu : 0 ≤ u := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
    have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin m) P hcnt hm₀ hint₀
      hB_pos hosc₀ hu
    have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin m) P hsub hmeas hbdd hlim
    have heq_rad := populationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim
    have hset : {x : Fin m → α |
        2 * populationRademacherComplexity (Fin m) P 𝒢 + u < empiricalSupExcess P 𝒢 x} ⊆
        {x : Fin m → α | u ≤ empiricalSupExcess P 𝒢₀ x -
          ∫ y, empiricalSupExcess P 𝒢₀ y ∂Measure.pi (fun _ : Fin m ↦ P)} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, heq_exc, heq_rad] at hx ⊢
      linarith
    have hexp_eq : -2 * (Fintype.card (Fin m) : ℝ) * u ^ 2 / B ^ 2 = -t := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hB_ne : B ≠ 0 := hB_pos.ne'
      dsimp only [u]
      rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm_ne, hB_ne]
    exact (measureReal_mono hset).trans (hmc.trans_eq (congrArg Real.exp hexp_eq))

/-- Two-sided PAC Rademacher discrepancy bound under uniform magnitude bound `C` and pairwise
oscillation `B ≥ 0` for `HasCountablePointwiseDense 𝒢`, parameterized by `exp (-t)`. -/
theorem measureReal_empiricalSupDiscrepancy_gt_two_mul_absRad_add_le_of_osc {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {C : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C)
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ g ∈ 𝒢, ∀ a b : α, |g a - g b| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → α |
          2 * absPopulationRademacherComplexity (Fin m) P 𝒢 + B * √(t / (2 * (m : ℝ))) <
            empiricalSupDiscrepancy P 𝒢 x} ≤
      Real.exp (-t) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · have hempty : {x : Fin m → α |
        2 * absPopulationRademacherComplexity (Fin m) P ∅ + B * √(t / (2 * (m : ℝ))) <
          empiricalSupDiscrepancy P ∅ x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, absPopulationRademacherComplexity_empty, mul_zero, zero_add,
        empiricalSupDiscrepancy_empty, mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hdisc0 : ∀ x : Fin m → α, empiricalSupDiscrepancy P 𝒢 x = 0 := fun x ↦ by
      have hint : ∀ g ∈ 𝒢, Integrable g P := fun g hg ↦
        Integrable.of_bound (hmeas g hg).aestronglyMeasurable C
          (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd g hg z))
      exact le_antisymm (empiricalSupDiscrepancy_le_of_osc P hint le_rfl hosc x)
        (empiricalSupDiscrepancy_nonneg _ _ _)
    have hrad_nn : 0 ≤ absPopulationRademacherComplexity (Fin m) P 𝒢 := by
      rw [absPopulationRademacherComplexity_def]
      exact integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg _ x
    have hempty : {x : Fin m → α |
        2 * absPopulationRademacherComplexity (Fin m) P 𝒢 + 0 * √(t / (2 * (m : ℝ))) <
          empiricalSupDiscrepancy P 𝒢 x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, hdisc0 x, zero_mul, add_zero, mem_empty_iff_false,
        iff_false, not_lt]
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hbdd g₀ hg₀ a₀)
    have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
    have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ C := fun g hg ↦ hbdd g (hsub hg)
    have hosc₀ : ∀ g ∈ 𝒢₀, ∀ a b : α, |g a - g b| ≤ B := fun g hg ↦ hosc g (hsub hg)
    have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦
      Integrable.of_bound (hm₀ g hg).aestronglyMeasurable C
        (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbd₀ g hg z))
    have hsym :=
      integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin m) P hcnt hm₀ hC_nn hbd₀
    let u : ℝ := B * √(t / (2 * (m : ℝ)))
    have hu : 0 ≤ u := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
    have hmc := measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc (κ := Fin m) P hcnt hm₀ hint₀
      hB_pos hosc₀ hu
    have heq_disc :=
      empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin m) P hsub hmeas hbdd hlim
    have heq_rad :=
      absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim
    have hset : {x : Fin m → α |
        2 * absPopulationRademacherComplexity (Fin m) P 𝒢 + u < empiricalSupDiscrepancy P 𝒢 x} ⊆
        {x : Fin m → α | u ≤ empiricalSupDiscrepancy P 𝒢₀ x -
          ∫ y, empiricalSupDiscrepancy P 𝒢₀ y ∂Measure.pi (fun _ : Fin m ↦ P)} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, heq_disc, heq_rad] at hx ⊢
      linarith
    have hexp_eq : -2 * (Fintype.card (Fin m) : ℝ) * u ^ 2 / B ^ 2 = -t := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hB_ne : B ≠ 0 := hB_pos.ne'
      dsimp only [u]
      rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm_ne, hB_ne]
    exact (measureReal_mono hset).trans (hmc.trans_eq (congrArg Real.exp hexp_eq))

end HoeffdingAndPAC

/-! ### 2. Half-Sample Inequalities and Coordinatewise Contraction -/

section ContractionAndHalfSample

private def halfLeftEmb (m : ℕ) : Fin m ↪ Fin (2 * m) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private def halfRightEmb (m : ℕ) : Fin m ↪ Fin (2 * m) :=
  ⟨fun i ↦ ⟨m + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩

private def splitSign (m : ℕ) (ε₁ ε₂ : Fin m → ℤˣ) (j : Fin (2 * m)) : ℤˣ :=
  if hj : j.1 < m then ε₁ ⟨j.1, hj⟩ else ε₂ ⟨j.1 - m, by omega⟩

private def splitSignEquiv (m : ℕ) :
    (Fin m → ℤˣ) × (Fin m → ℤˣ) ≃ (Fin (2 * m) → ℤˣ) where
  toFun p := splitSign m p.1 p.2
  invFun ε := (fun i ↦ ε (halfLeftEmb m i), fun i ↦ ε (halfRightEmb m i))
  left_inv p := by
    apply Prod.ext <;> funext i
    · change splitSign m p.1 p.2 ⟨i.1, by omega⟩ = p.1 i
      dsimp [splitSign]
      split_ifs with h
      · exact congrArg p.1 (Fin.ext rfl)
      · exact False.elim (h i.isLt)
    · change splitSign m p.1 p.2 ⟨m + i.1, by omega⟩ = p.2 i
      dsimp [splitSign]
      split_ifs with h
      · omega
      · exact congrArg p.2 (Fin.ext (show m + i.1 - m = i.1 by omega))
  right_inv ε := by
    funext j
    dsimp [splitSign]
    split_ifs with hj
    · exact congrArg ε (Fin.ext rfl)
    · exact congrArg ε (Fin.ext (by change m + (j.1 - m) = j.1; omega))

private lemma sum_splitSign {α : Type*} (m : ℕ) (ε₁ ε₂ : Fin m → ℤˣ) (x : Fin (2 * m) → α)
    (f : α → ℝ) :
    ∑ j : Fin (2 * m), ((splitSign m ε₁ ε₂ j : ℤ) : ℝ) * f (x j) =
      (∑ i : Fin m, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) +
        ∑ i : Fin m, ((ε₂ i : ℤ) : ℝ) * f (x (halfRightEmb m i)) := by
  have heq : 2 * m = m + m := two_mul m
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr heq.symm
  rw [← e.sum_comp]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : e (Fin.castAdd m i) = halfLeftEmb m i := Fin.ext rfl
    rw [hidx]
    have hs : splitSign m ε₁ ε₂ (halfLeftEmb m i) = ε₁ i := by
      change splitSign m ε₁ ε₂ ⟨i.1, by omega⟩ = ε₁ i
      dsimp [splitSign]
      split_ifs with h
      · exact congrArg ε₁ (Fin.ext rfl)
      · exact False.elim (h i.isLt)
    rw [hs]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : e (Fin.natAdd m i) = halfRightEmb m i :=
      Fin.ext (show (e (Fin.natAdd m i)).1 = (halfRightEmb m i).1 by
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rfl)
    rw [hidx]
    have hs : splitSign m ε₁ ε₂ (halfRightEmb m i) = ε₂ i := by
      change splitSign m ε₁ ε₂ ⟨m + i.1, by omega⟩ = ε₂ i
      dsimp [splitSign]
      split_ifs with h
      · omega
      · exact congrArg ε₂ (Fin.ext (show m + i.1 - m = i.1 by omega))
    rw [hs]

private lemma bddAbove_rad_sum {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) (x : κ → α) (ε : κ → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  refine ⟨max 0 C, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|
      ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (x i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, C := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hpos.le)
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd f hf (x i)]
    _ = C := by simp [hpos.ne']
    _ ≤ max 0 C := le_max_right 0 C

private lemma bddAbove_abs_rad_sum {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {C : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) (x : κ → α) (ε : κ → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦
      |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  refine ⟨max 0 C, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  dsimp only
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|
      ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (x i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, C := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hpos.le)
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd f hf (x i)]
    _ = C := by simp [hpos.ne']
    _ ≤ max 0 C := le_max_right 0 C

/-- Half-sample population Rademacher inequality: $\mathcal{R}_m(\mathcal{F}) \le
2 \mathcal{R}_{2m}(\mathcal{F})$ for any bounded measurable function class. -/
theorem populationRademacherComplexity_le_two_mul_double {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (m : ℕ) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    populationRademacherComplexity (Fin m) P ℱ ≤
      2 * populationRademacherComplexity (Fin (2 * m)) P ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim,
    populationRademacherComplexity_eq_of_pointwiseDense P (Fin (2 * m)) hsub hbdd hlim]
  have hbdd₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ C := fun f hf ↦ hbdd f (hsub hf)
  have hmeas₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hne₀ : ℱ₀.Nonempty := by
    obtain ⟨u, hu, _⟩ := hlim f₀ hf₀
    exact ⟨u 0, hu 0⟩
  have hpt : ∀ x : Fin (2 * m) → α,
      empiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i)) ≤
        2 * empiricalRademacherComplexity ℱ₀ x := fun x ↦ by
    simp only [empiricalRademacherComplexity_def, Fintype.card_fin]
    let Φ : (Fin (2 * m) → ℤˣ) → ℝ := fun ε ↦
      sSup ((fun f : α → ℝ ↦ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((ε j : ℤ) : ℝ) * f (x j)) '' ℱ₀)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsup_le : ∀ ε₁ ε₂ : Fin m → ℤˣ,
        sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀) ≤
          Φ (splitSign m ε₁ ε₂) + Φ (splitSign m ε₁ (-ε₂)) := fun ε₁ ε₂ ↦ by
      refine csSup_le (hne₀.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hsum_id : ((m : ℕ) : ℝ)⁻¹ * ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i)) =
          (((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ ε₂ j : ℤ) : ℝ) * f (x j)) +
            (((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ (-ε₂) j : ℤ) : ℝ) * f (x j)) := by
        rw [sum_splitSign, sum_splitSign]
        simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hm_ne]
        ring
      dsimp only
      rw [hsum_id]
      have hbd_a : BddAbove ((fun f : α → ℝ ↦
          ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ ε₂ j : ℤ) : ℝ) * f (x j)) '' ℱ₀) := by
        simpa only [Fintype.card_fin] using bddAbove_rad_sum hbdd₀ x (splitSign m ε₁ ε₂)
      have hbd_b : BddAbove ((fun f : α → ℝ ↦
          ((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ (-ε₂) j : ℤ) : ℝ) * f (x j)) '' ℱ₀) := by
        simpa only [Fintype.card_fin] using bddAbove_rad_sum hbdd₀ x (splitSign m ε₁ (-ε₂))
      exact add_le_add
        (le_csSup hbd_a (mem_image_of_mem _ hf))
        (le_csSup hbd_b (mem_image_of_mem _ hf))
    have hexp_pos : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ), Φ (splitSign m p.1 p.2)) =
        𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Fintype.expect_equiv (splitSignEquiv m) _ _ fun _ ↦ rfl
    let negEquiv : ((Fin m → ℤˣ) × (Fin m → ℤˣ)) ≃ (Fin (2 * m) → ℤˣ) :=
      ((Equiv.refl _).prodCongr (Equiv.neg _)).trans (splitSignEquiv m)
    have hexp_neg : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ), Φ (splitSign m p.1 (-p.2))) =
        𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Fintype.expect_equiv negEquiv _ _ fun _ ↦ rfl
    have hexp_le : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ),
        sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((p.1 i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀)) ≤
        2 * 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε := by
      have h1 := Finset.expect_le_expect (s := (Finset.univ : Finset ((Fin m → ℤˣ) × (Fin m → ℤˣ))))
        fun p _ ↦ hsup_le p.1 p.2
      rw [Finset.expect_add_distrib, hexp_pos, hexp_neg] at h1
      linarith
    have hconst : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ),
        sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((p.1 i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀)) =
        𝔼 ε₁ : Fin m → ℤˣ,
          sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl fun ε₁ _ ↦ ?_
      dsimp only
      exact Finset.expect_const Finset.univ_nonempty _
    have hfinal : (𝔼 ε₁ : Fin m → ℤˣ,
        sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀)) ≤
        2 * 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε := hconst ▸ hexp_le
    have hcongr_l :
        (@Finset.expect _ _ _ _
            (@Finset.univ (Fin m → ℤˣ) (@Pi.instFintype _ _ (Classical.decEq (Fin m)) _ _))
            fun ε₁ ↦ sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀)) =
          𝔼 ε₁ : Fin m → ℤˣ, sSup ((fun f : α → ℝ ↦ ((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))) '' ℱ₀) :=
      Finset.expect_congr (by ext; simp) fun _ _ ↦ rfl
    have hcongr_r :
        (@Finset.expect _ _ _ _
            (@Finset.univ (Fin (2 * m) → ℤˣ)
              (@Pi.instFintype _ _ (Classical.decEq (Fin (2 * m))) _ _))
            Φ) = 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Finset.expect_congr (by ext; simp) fun _ _ ↦ rfl
    exact hcongr_l.le.trans (hfinal.trans (mul_le_mul_of_nonneg_left hcongr_r.symm.le zero_le_two))
  have hmp : MeasurePreserving (fun (x : Fin (2 * m) → α) (i : Fin m) ↦ x (halfLeftEmb m i))
      (Measure.pi fun _ : Fin (2 * m) ↦ P) (Measure.pi fun _ : Fin m ↦ P) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (2 * m) ↦ P) (halfLeftEmb m)
  have hint_m := integrable_empiricalRademacherComplexity_of_bdd (κ := Fin m) P hcnt hmeas₀ hC hbdd₀
  have hint_2m :=
    integrable_empiricalRademacherComplexity_of_bdd (κ := Fin (2 * m)) P hcnt hmeas₀ hC hbdd₀
  have hcomp_eq :
      ∫ x : Fin m → α, empiricalRademacherComplexity ℱ₀ x ∂Measure.pi (fun _ : Fin m ↦ P) =
        ∫ x : Fin (2 * m) → α, empiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i))
          ∂Measure.pi (fun _ : Fin (2 * m) ↦ P) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hint_m.aestronglyMeasurable)]
  have hint_comp : Integrable
      (fun x : Fin (2 * m) → α ↦ empiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i)))
      (Measure.pi fun _ : Fin (2 * m) ↦ P) :=
    hmp.integrable_comp_of_integrable hint_m
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def, hcomp_eq,
    ← integral_const_mul]
  exact integral_mono_ae hint_comp (hint_2m.const_mul 2) (ae_of_all _ hpt)

/-- Half-sample two-sided population Rademacher inequality: $\mathcal{R}_m^{|\cdot|}(\mathcal{F})
\le 2 \mathcal{R}_{2m}^{|\cdot|}(\mathcal{F})$. -/
theorem absPopulationRademacherComplexity_le_two_mul_double {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (m : ℕ) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ C) :
    absPopulationRademacherComplexity (Fin m) P ℱ ≤
      2 * absPopulationRademacherComplexity (Fin (2 * m)) P ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbdd f₀ hf₀ a₀)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd hlim,
    absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin (2 * m)) hsub hbdd hlim]
  have hbdd₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ C := fun f hf ↦ hbdd f (hsub hf)
  have hmeas₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas f (hsub hf)
  have hne₀ : ℱ₀.Nonempty := by
    obtain ⟨u, hu, _⟩ := hlim f₀ hf₀
    exact ⟨u 0, hu 0⟩
  have hpt : ∀ x : Fin (2 * m) → α,
      absEmpiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i)) ≤
        2 * absEmpiricalRademacherComplexity ℱ₀ x := fun x ↦ by
    simp only [absEmpiricalRademacherComplexity_def, Fintype.card_fin]
    let Φ : (Fin (2 * m) → ℤˣ) → ℝ := fun ε ↦
      sSup ((fun f : α → ℝ ↦ |((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((ε j : ℤ) : ℝ) * f (x j)|) '' ℱ₀)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsup_le : ∀ ε₁ ε₂ : Fin m → ℤˣ,
        sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀) ≤
          Φ (splitSign m ε₁ ε₂) + Φ (splitSign m ε₁ (-ε₂)) := fun ε₁ ε₂ ↦ by
      refine csSup_le (hne₀.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hsum_id : ((m : ℕ) : ℝ)⁻¹ * ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i)) =
          (((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ ε₂ j : ℤ) : ℝ) * f (x j)) +
            (((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ (-ε₂) j : ℤ) : ℝ) * f (x j)) := by
        rw [sum_splitSign, sum_splitSign]
        simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hm_ne]
        ring
      dsimp only
      rw [hsum_id]
      have hbd_a : BddAbove ((fun f : α → ℝ ↦
          |((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ ε₂ j : ℤ) : ℝ) * f (x j)|) '' ℱ₀) := by
        simpa only [Fintype.card_fin] using bddAbove_abs_rad_sum hbdd₀ x (splitSign m ε₁ ε₂)
      have hbd_b : BddAbove ((fun f : α → ℝ ↦
          |((2 * m : ℕ) : ℝ)⁻¹ * ∑ j, ((splitSign m ε₁ (-ε₂) j : ℤ) : ℝ) * f (x j)|) '' ℱ₀) := by
        simpa only [Fintype.card_fin] using bddAbove_abs_rad_sum hbdd₀ x (splitSign m ε₁ (-ε₂))
      exact (abs_add_le _ _).trans (add_le_add
        (le_csSup hbd_a (mem_image_of_mem _ hf))
        (le_csSup hbd_b (mem_image_of_mem _ hf)))
    have hexp_pos : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ), Φ (splitSign m p.1 p.2)) =
        𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Fintype.expect_equiv (splitSignEquiv m) _ _ fun _ ↦ rfl
    let negEquiv : ((Fin m → ℤˣ) × (Fin m → ℤˣ)) ≃ (Fin (2 * m) → ℤˣ) :=
      ((Equiv.refl _).prodCongr (Equiv.neg _)).trans (splitSignEquiv m)
    have hexp_neg : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ), Φ (splitSign m p.1 (-p.2))) =
        𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Fintype.expect_equiv negEquiv _ _ fun _ ↦ rfl
    have hexp_le : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ),
        sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((p.1 i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀)) ≤
        2 * 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε := by
      have h1 := Finset.expect_le_expect (s := (Finset.univ : Finset ((Fin m → ℤˣ) × (Fin m → ℤˣ))))
        fun p _ ↦ hsup_le p.1 p.2
      rw [Finset.expect_add_distrib, hexp_pos, hexp_neg] at h1
      linarith
    have hconst : (𝔼 p : (Fin m → ℤˣ) × (Fin m → ℤˣ),
        sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((p.1 i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀)) =
        𝔼 ε₁ : Fin m → ℤˣ,
          sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl fun ε₁ _ ↦ ?_
      dsimp only
      exact Finset.expect_const Finset.univ_nonempty _
    have hfinal : (𝔼 ε₁ : Fin m → ℤˣ,
        sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
            ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀)) ≤
        2 * 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε := hconst ▸ hexp_le
    have hcongr_l :
        (@Finset.expect _ _ _ _
            (@Finset.univ (Fin m → ℤˣ) (@Pi.instFintype _ _ (Classical.decEq (Fin m)) _ _))
            fun ε₁ ↦ sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀)) =
          𝔼 ε₁ : Fin m → ℤˣ, sSup ((fun f : α → ℝ ↦ |((m : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε₁ i : ℤ) : ℝ) * f (x (halfLeftEmb m i))|) '' ℱ₀) :=
      Finset.expect_congr (by ext; simp) fun _ _ ↦ rfl
    have hcongr_r :
        (@Finset.expect _ _ _ _
            (@Finset.univ (Fin (2 * m) → ℤˣ)
              (@Pi.instFintype _ _ (Classical.decEq (Fin (2 * m))) _ _))
            Φ) = 𝔼 ε : Fin (2 * m) → ℤˣ, Φ ε :=
      Finset.expect_congr (by ext; simp) fun _ _ ↦ rfl
    exact hcongr_l.le.trans (hfinal.trans (mul_le_mul_of_nonneg_left hcongr_r.symm.le zero_le_two))
  have hmp : MeasurePreserving (fun (x : Fin (2 * m) → α) (i : Fin m) ↦ x (halfLeftEmb m i))
      (Measure.pi fun _ : Fin (2 * m) ↦ P) (Measure.pi fun _ : Fin m ↦ P) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (2 * m) ↦ P) (halfLeftEmb m)
  have hint_m :=
    integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin m) P hcnt hmeas₀ hC hbdd₀
  have hint_2m :=
    integrable_absEmpiricalRademacherComplexity_of_bdd (κ := Fin (2 * m)) P hcnt hmeas₀ hC hbdd₀
  have hcomp_eq :
      ∫ x : Fin m → α, absEmpiricalRademacherComplexity ℱ₀ x ∂Measure.pi (fun _ : Fin m ↦ P) =
        ∫ x : Fin (2 * m) → α, absEmpiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i))
          ∂Measure.pi (fun _ : Fin (2 * m) ↦ P) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hint_m.aestronglyMeasurable)]
  have hint_comp : Integrable
      (fun x : Fin (2 * m) → α ↦ absEmpiricalRademacherComplexity ℱ₀ (fun i ↦ x (halfLeftEmb m i)))
      (Measure.pi fun _ : Fin (2 * m) ↦ P) :=
    hmp.integrable_comp_of_integrable hint_m
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def, hcomp_eq,
    ← integral_const_mul]
  exact integral_mono_ae hint_comp (hint_2m.const_mul 2) (ae_of_all _ hpt)

/-- Empirical coordinatewise Ledoux–Talagrand Lipschitz contraction for compositions
`z ↦ ψ z (f (proj z))` along a projection `proj : β → α`, without assuming `ψ z 0 = 0`. -/
theorem empiricalRademacherComplexity_comp_coord_lipschitz_le {α β κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {proj : β → α} {ψ : β → ℝ → ℝ} (z : κ → β)
    (hbdd_f : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (proj (z i))| ≤ C)
    (hbdd_ψ : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |ψ (z i) (f (proj (z i)))| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (hψ : ∀ b u v, |ψ b u - ψ b v| ≤ L * |u - v|) :
    empiricalRademacherComplexity ((fun f b ↦ ψ b (f (proj b))) '' ℱ) z ≤
      L * empiricalRademacherComplexity ℱ (proj ∘ z) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  obtain ⟨C₁, hC₁⟩ := hbdd_f
  obtain ⟨C₂, hC₂⟩ := hbdd_ψ
  have hbd₁ : ∀ ε : κ → ℤˣ, BddAbove ((fun f : α → ℝ ↦
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (proj (z i))) '' ℱ) :=
    fun ε ↦ by
      refine ⟨max 0 C₁, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * f (proj (z i))|
          ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (proj (z i))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
        _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, C₁ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hpos.le)
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hC₁ f hf i]
        _ = C₁ := by simp [hpos.ne']
        _ ≤ max 0 C₁ := le_max_right 0 C₁
  simp only [empiricalRademacherComplexity_def, Function.comp_apply]
  have hnn : 0 ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ f ∈ ℱ,
      sSup ((fun h : β → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * h (z i)) '' ((fun f b ↦ ψ b (f (proj b))) '' ℱ)) - η <
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * ψ (z i) (f (proj (z i))) :=
    fun ε ↦ by
      obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup ((hℱ.image _).image _) (sub_lt_self _ hη)
      exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image fun δ i ↦ f δ (proj (z i))
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hlhs :
      (𝔼 ε : κ → ℤˣ, sSup ((fun h : β → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * h (z i)) '' ((fun f b ↦ ψ b (f (proj b))) '' ℱ))) - η ≤
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * 𝔼 ε : κ → ℤˣ,
          T₀.sup' hT₀ fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * ψ (z i) (t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : κ → ℝ ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * ψ (z i) (t i))
        (Finset.mem_image_of_mem (fun δ i ↦ f δ (proj (z i))) (Finset.mem_univ ε))) hnn
  have hrhs :
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (𝔼 ε : κ → ℤˣ,
          T₀.sup' hT₀ fun t ↦ ∑ i : κ, ((ε i : ℤ) : ℝ) * t i) ≤
        𝔼 ε : κ → ℤˣ, sSup ((fun u : α → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * u (proj (z i))) '' ℱ) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact le_csSup (hbd₁ ε) (mem_image_of_mem _ (hf_mem δ))
  have hcon := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL (fun i t ↦ ψ (z i) t)
    (fun i a b ↦ hψ (z i) a b)
  have hmid := (mul_le_mul_of_nonneg_left hcon hnn).trans_eq (mul_left_comm _ L _)
  have hcomb : (𝔼 ε : κ → ℤˣ, sSup ((fun h : β → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * h (z i)) '' ((fun f b ↦ ψ b (f (proj b))) '' ℱ))) - η ≤
      L * 𝔼 ε : κ → ℤˣ, sSup ((fun u : α → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * u (proj (z i))) '' ℱ) :=
    hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))
  exact sub_le_iff_le_add.mp hcomb

/-- Population coordinatewise Ledoux–Talagrand Lipschitz contraction for compositions
`z ↦ ψ z (f (proj z))` under `P : Measure β`, bounding complexity against `P.map proj`. -/
theorem populationRademacherComplexity_comp_coord_lipschitz_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure β) [IsProbabilityMeasure P] (m : ℕ)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas_f : ∀ f ∈ ℱ, Measurable f)
    {C₁ : ℝ} (hbdd_f : ∀ f ∈ ℱ, ∀ a, |f a| ≤ C₁)
    {proj : β → α} (hproj : Measurable proj)
    {ψ : β → ℝ → ℝ} (hmeas_ψ : ∀ f ∈ ℱ, Measurable (fun b ↦ ψ b (f (proj b))))
    {C₂ : ℝ} (hbdd_ψ : ∀ f ∈ ℱ, ∀ b, |ψ b (f (proj b))| ≤ C₂)
    {L : ℝ} (hL : 0 ≤ L) (hψ : ∀ b u v, |ψ b u - ψ b v| ≤ L * |u - v|) :
    populationRademacherComplexity (Fin m) P ((fun f b ↦ ψ b (f (proj b))) '' ℱ) ≤
      L * populationRademacherComplexity (Fin m) (P.map proj) ℱ := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hbdd_f f₀ hf₀ (proj a₀))
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hbdd_ψ f₀ hf₀ a₀)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let 𝒢 : Set (β → ℝ) := (fun f b ↦ ψ b (f (proj b))) '' ℱ
  let 𝒢₀ : Set (β → ℝ) := (fun f b ↦ ψ b (f (proj b))) '' ℱ₀
  have hsub_g : 𝒢₀ ⊆ 𝒢 := image_mono hsub
  have hcnt_g : 𝒢₀.Countable := hcnt.image _
  have hlim_g : ∀ g ∈ 𝒢, ∃ u : ℕ → β → ℝ, (∀ k, u k ∈ 𝒢₀) ∧
      ∀ b, Tendsto (fun k ↦ u k b) atTop (𝓝 (g b)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, huf⟩ := hlim f hf
    refine ⟨fun k b ↦ ψ b (u k (proj b)), fun k ↦ mem_image_of_mem _ (hu k), fun b ↦ ?_⟩
    have hcont_b : Continuous (ψ b) :=
      Metric.continuous_iff.mpr fun u₀ ε hε ↦ ⟨ε / (L + 1), div_pos hε (by linarith),
        fun u₁ hu ↦ by
          rw [Real.dist_eq] at hu ⊢
          exact (hψ b u₁ u₀).trans_lt (by
            calc L * |u₁ - u₀| ≤ L * (ε / (L + 1)) := by gcongr
              _ < (L + 1) * (ε / (L + 1)) := by
                  gcongr
                  linarith
              _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)])⟩
    exact hcont_b.continuousAt.tendsto.comp (huf (proj b))
  have hbd_g : ∀ g ∈ 𝒢, ∀ b, |g b| ≤ C₂ := by
    rintro _ ⟨f, hf, rfl⟩ b
    exact hbdd_ψ f hf b
  have hbd_g₀ : ∀ g ∈ 𝒢₀, ∀ b, |g b| ≤ C₂ := fun g hg ↦ hbd_g g (hsub_g hg)
  have hm_g₀ : ∀ g ∈ 𝒢₀, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact hmeas_ψ f (hsub hf)
  have hm_f₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hmeas_f f (hsub hf)
  have hbd_f₀ : ∀ f ∈ ℱ₀, ∀ a, |f a| ≤ C₁ := fun f hf ↦ hbdd_f f (hsub hf)
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub_g hbd_g hlim_g,
    populationRademacherComplexity_eq_of_pointwiseDense (P.map proj) (Fin m) hsub hbdd_f hlim]
  have hmp : MeasurePreserving (fun (z : Fin m → β) (i : Fin m) ↦ proj (z i))
      (Measure.pi fun _ : Fin m ↦ P) (Measure.pi fun _ : Fin m ↦ P.map proj) := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ hproj.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hproj.aemeasurable]
  have : IsProbabilityMeasure (P.map proj) :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have hint_f₀ :=
    integrable_empiricalRademacherComplexity_of_bdd (κ := Fin m) (P.map proj) hcnt hm_f₀ hC₁ hbd_f₀
  have hcomp_eq :
      ∫ x : Fin m → α, empiricalRademacherComplexity ℱ₀ x ∂Measure.pi (fun _ : Fin m ↦ P.map proj) =
        ∫ z : Fin m → β, empiricalRademacherComplexity ℱ₀ (proj ∘ z)
          ∂Measure.pi (fun _ : Fin m ↦ P) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hint_f₀.aestronglyMeasurable)]
    rfl
  have hint_comp : Integrable
      (fun z : Fin m → β ↦ empiricalRademacherComplexity ℱ₀ (proj ∘ z))
      (Measure.pi fun _ : Fin m ↦ P) :=
    hmp.integrable_comp_of_integrable hint_f₀
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def, hcomp_eq,
    ← integral_const_mul]
  refine integral_mono_ae
    (integrable_empiricalRademacherComplexity_of_bdd P hcnt_g hm_g₀ hC₂ hbd_g₀)
    (hint_comp.const_mul L)
    (ae_of_all _ fun z ↦ ?_)
  exact empiricalRademacherComplexity_comp_coord_lipschitz_le z
    ⟨C₁, fun f hf i ↦ hbd_f₀ f hf (proj (z i))⟩
    ⟨C₂, fun f hf i ↦ hbdd_ψ f (hsub hf) (z i)⟩ hL hψ

end ContractionAndHalfSample

/-! ### 3. Antitone `[0, M]` Dudley Bound (`48 M / √m`) and Pointwise-Dense Thresholds -/

section AntitoneDudley

private lemma antitone_absEmpiricalRademacherComplexity_finset_le {α : Type*} {m : ℕ} (hm : 0 < m)
    (x : Fin m → α) {S : Finset (α → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ S, ∀ a : α, f a ∈ Icc (0 : ℝ) M)
    (hchain : ∀ f ∈ S, ∀ g ∈ S, (∀ a : α, f a ≤ g a) ∨ (∀ a : α, g a ≤ f a)) :
    absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤ 48 * M / √(m : ℝ) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hzero : absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x = 0 := by
      refine le_antisymm ?_ (absEmpiricalRademacherComplexity_nonneg _ x)
      refine absEmpiricalRademacherComplexity_le_of_bdd le_rfl fun f hf i ↦ ?_
      have h0 := hbdd f hf (x i)
      rw [show f (x i) = 0 from le_antisymm h0.2 h0.1, abs_zero]
    rw [hzero]
    positivity
  let S₀ : Finset (α → ℝ) := insert (0 : α → ℝ) S
  have h0_mem : (0 : α → ℝ) ∈ S₀ := Finset.mem_insert_self 0 S
  have hbdd₀ : ∀ f ∈ S₀, ∀ a : α, f a ∈ Icc (0 : ℝ) M := fun f hf a ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · exact ⟨le_rfl, hM_pos.le⟩
    · exact hbdd f hfS a
  have hchain₀ : ∀ f ∈ S₀, ∀ g ∈ S₀, (∀ a : α, f a ≤ g a) ∨ (∀ a : α, g a ≤ f a) :=
    fun f hf g hg ↦ by
      rcases Finset.mem_insert.mp hf with rfl | hfS
      · exact Or.inl fun a ↦ (hbdd₀ g hg a).1
      · rcases Finset.mem_insert.mp hg with rfl | hgS
        · exact Or.inr fun a ↦ (hbdd f hfS a).1
        · exact hchain f hfS g hgS
  have hmono : absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x ≤
      absEmpiricalRademacherComplexity (S₀ : Set (α → ℝ)) x :=
    absEmpiricalRademacherComplexity_mono (Finset.coe_subset.mpr (Finset.subset_insert 0 S))
      ⟨M, fun f hf i ↦ abs_le.mpr ⟨by linarith [(hbdd₀ f hf (x i)).1], (hbdd₀ f hf (x i)).2⟩⟩
  have hdiam : ∀ f ∈ S₀, ∀ g ∈ S₀, empiricalL2Dist x f g ≤ M := fun f hf g hg ↦ by
    rw [empiricalL2Dist_def]
    refine Real.sqrt_le_iff.mpr ⟨hM_pos.le, ?_⟩
    have hpt : ∀ i : Fin m, (f (x i) - g (x i)) ^ 2 ≤ M ^ 2 := fun i ↦ by
      have hf' := hbdd₀ f hf (x i)
      have hg' := hbdd₀ g hg (x i)
      have habs : |f (x i) - g (x i)| ≤ M :=
        abs_le.mpr ⟨by linarith [hf'.1, hg'.2], by linarith [hf'.2, hg'.1]⟩
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (f (x i) - g (x i))]) habs
    calc empiricalExpectation x (fun a ↦ (f a - g a) ^ 2)
        ≤ empiricalExpectation x (fun _ ↦ M ^ 2) :=
          empiricalExpectation_mono (f := fun a ↦ (f a - g a) ^ 2) (g := fun _ ↦ M ^ 2) hpt
      _ = M ^ 2 := empiricalExpectation_const x (M ^ 2)
  have hdud := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x h0_mem
    hM_pos.le hdiam
  rw [Fintype.card_fin] at hdud
  let A : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (S₀ : Set (α → ℝ))
  have hA_fin : A.Finite := (Set.Finite.image _ S₀.finite_toSet)
  have hcov_bound : ∀ ε : ℝ, 0 < ε → ε ≤ M →
      ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤ 2 * (M / ε) ^ 2 := by
    intro ε hε_pos hε_le
    let k : ℕ := Nat.floor (M ^ 2 / ε ^ 2) + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hk_gt : M ^ 2 / ε ^ 2 < k := by
      simpa [k] using Nat.lt_floor_add_one (M ^ 2 / ε ^ 2)
    have hk_le : (k : ℝ) ≤ 2 * (M / ε) ^ 2 := by
      have hratio : 1 ≤ M ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε_pos)).mpr
        (sq_le_sq' (by linarith) hε_le)
      have hfl : (Nat.floor (M ^ 2 / ε ^ 2) : ℝ) ≤ M ^ 2 / ε ^ 2 :=
        Nat.floor_le (by positivity)
      calc (k : ℝ) = (Nat.floor (M ^ 2 / ε ^ 2) : ℝ) + 1 := by push_cast [k]; ring
        _ ≤ M ^ 2 / ε ^ 2 + M ^ 2 / ε ^ 2 := add_le_add hfl hratio
        _ = 2 * (M / ε) ^ 2 := by rw [div_pow]; ring
    let bucket : (α → ℝ) → Fin k := fun f ↦
      ⟨min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x f / M)),
        lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk_pos Nat.one_pos)⟩
    let B_img : Finset (Fin k) := S₀.image bucket
    have hex_rep : ∀ j ∈ B_img, ∃ f ∈ S₀, bucket f = j := fun j hj ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨f, hf, rfl⟩
    let rep : Fin k → (α → ℝ) := fun j ↦
      if hj : j ∈ B_img then (hex_rep j hj).choose else 0
    have hrep_mem : ∀ j ∈ B_img, rep j ∈ S₀ ∧ bucket (rep j) = j := fun j hj ↦ by
      simp only [rep, hj, ↓reduceDIte]
      exact (hex_rep j hj).choose_spec
    let C : Finset (EmpiricalL2 x) := B_img.image fun j ↦ toEmpiricalL2 x (rep j)
    have hC_sub : (C : Set (EmpiricalL2 x)) ⊆ A := by
      intro p hp
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact ⟨rep j', Finset.mem_coe.mpr (hrep_mem j' hj').1, rfl⟩
    have hbucket_dist : ∀ f ∈ S₀, ∀ g ∈ S₀, bucket f = bucket g →
        empiricalL2Dist x f g ≤ ε := fun f hf g hg hbg ↦ by
      have hsame_idx : min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x f / M)) =
          min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x g / M)) :=
        congrArg Fin.val hbg
      have hexp_mem : ∀ h ∈ S₀, empiricalExpectation x h ∈ Icc (0 : ℝ) M := fun h hh ↦
        ⟨(empiricalExpectation_zero x).symm.le.trans
            (empiricalExpectation_mono (f := fun _ ↦ (0 : ℝ)) (g := h)
              fun i ↦ (hbdd₀ h hh (x i)).1),
         (empiricalExpectation_mono (f := h) (g := fun _ ↦ M)
            fun i ↦ (hbdd₀ h hh (x i)).2).trans (empiricalExpectation_const x M).le⟩
      have hidx_interval : ∀ h ∈ S₀,
          let j := min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x h / M))
          (j : ℝ) * (M / k) ≤ empiricalExpectation x h ∧
            empiricalExpectation x h ≤ ((j : ℝ) + 1) * (M / k) := fun h hh ↦ by
        intro j
        let s : ℝ := (k : ℝ) * empiricalExpectation x h / M
        have hs_nn : 0 ≤ s := by
          have := (hexp_mem h hh).1
          positivity
        have hs_le_k : s ≤ k := by
          have := (hexp_mem h hh).2
          rw [div_le_iff₀ hM_pos]
          nlinarith
        rcases le_total (k - 1) (Nat.floor s) with hge | hlt
        · have hj_eq : j = k - 1 := min_eq_left hge
          have hfl_ge : (k - 1 : ℝ) ≤ s := by
            have hk1 : (k - 1 : ℝ) = ((k - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hk_pos, Nat.cast_one]
            exact hk1 ▸ (Nat.cast_le.mpr hge).trans (Nat.floor_le hs_nn)
          have hlo : (k - 1 : ℝ) * (M / k) ≤ empiricalExpectation x h := by
            rw [show empiricalExpectation x h = s * (M / k) by
              dsimp [s]; field_simp [hM_pos.ne', hk_ne]]
            exact mul_le_mul_of_nonneg_right hfl_ge (by positivity)
          have hhi : empiricalExpectation x h ≤ ((k - 1 : ℝ) + 1) * (M / k) := by
            rw [show ((k - 1 : ℝ) + 1) * (M / k) = M by
              ring_nf; field_simp [hk_ne]]
            exact (hexp_mem h hh).2
          rw [hj_eq, Nat.cast_sub hk_pos, Nat.cast_one]
          exact ⟨hlo, hhi⟩
        · have hj_eq : j = Nat.floor s := min_eq_right hlt
          have hfl_lo : (Nat.floor s : ℝ) ≤ s := Nat.floor_le hs_nn
          have hfl_hi : s ≤ (Nat.floor s : ℝ) + 1 := (Nat.lt_floor_add_one s).le
          rw [hj_eq]
          constructor
          · rw [show empiricalExpectation x h = s * (M / k) by
              dsimp [s]; field_simp [hM_pos.ne', hk_ne]]
            exact mul_le_mul_of_nonneg_right hfl_lo (by positivity)
          · rw [show empiricalExpectation x h = s * (M / k) by
              dsimp [s]; field_simp [hM_pos.ne', hk_ne]]
            exact mul_le_mul_of_nonneg_right hfl_hi (by positivity)
      have hf_int := hidx_interval f hf
      have hg_int := hidx_interval g hg
      rw [← hsame_idx] at hg_int
      have hdiff_mean : |empiricalExpectation x f - empiricalExpectation x g| ≤ M / k := by
        dsimp only at hf_int hg_int
        have h1 : ((min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x f / M)) : ℕ) : ℝ) *
            (M / k) + M / k =
            (((min (k - 1) (Nat.floor ((k : ℝ) * empiricalExpectation x f / M)) : ℕ) : ℝ) + 1) *
              (M / k) := by ring
        exact abs_le.mpr ⟨by linarith [hf_int.1, hg_int.2, h1],
          by linarith [hf_int.2, hg_int.1, h1]⟩
      rw [empiricalL2Dist_def]
      refine Real.sqrt_le_iff.mpr ⟨hε_pos.le, ?_⟩
      have hsq_le : ∀ i : Fin m, (f (x i) - g (x i)) ^ 2 ≤ M * |f (x i) - g (x i)| := fun i ↦ by
        have habs : |f (x i) - g (x i)| ≤ M := by
          have hf' := hbdd₀ f hf (x i)
          have hg' := hbdd₀ g hg (x i)
          exact abs_le.mpr ⟨by linarith [hf'.1, hg'.2], by linarith [hf'.2, hg'.1]⟩
        calc (f (x i) - g (x i)) ^ 2 = |f (x i) - g (x i)| * |f (x i) - g (x i)| := by
              rw [← sq_abs, sq]
          _ ≤ M * |f (x i) - g (x i)| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      have hchain_abs : empiricalExpectation x (fun a ↦ |f a - g a|) =
          |empiricalExpectation x f - empiricalExpectation x g| := by
        rcases hchain₀ f hf g hg with hfg | hgf
        · have heq : ∀ a, |f a - g a| = g a - f a := fun a ↦ by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hfg a))]
          simp_rw [heq, empiricalExpectation_sub]
          rw [abs_sub_comm, abs_of_nonneg
            (sub_nonneg.mpr (empiricalExpectation_mono (x := x) fun i ↦ hfg (x i)))]
        · have heq : ∀ a, |f a - g a| = f a - g a := fun a ↦
            abs_of_nonneg (sub_nonneg.mpr (hgf a))
          simp_rw [heq, empiricalExpectation_sub]
          rw [abs_of_nonneg
            (sub_nonneg.mpr (empiricalExpectation_mono (x := x) fun i ↦ hgf (x i)))]
      calc empiricalExpectation x (fun a ↦ (f a - g a) ^ 2)
          ≤ empiricalExpectation x (fun a ↦ M * |f a - g a|) := empiricalExpectation_mono hsq_le
        _ = M * |empiricalExpectation x f - empiricalExpectation x g| := by
            rw [empiricalExpectation_const_mul, hchain_abs]
        _ ≤ M * (M / k) := mul_le_mul_of_nonneg_left hdiff_mean hM_pos.le
        _ = M ^ 2 / k := by ring
        _ ≤ ε ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            exact (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hk_gt |>.le.trans_eq (by ring)
    have hC_cov : Metric.IsCover (Real.toNNReal ε) A (C : Set (EmpiricalL2 x)) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      rintro _ ⟨f, hf, rfl⟩
      have hb_mem : bucket f ∈ B_img := Finset.mem_image_of_mem _ hf
      refine mem_iUnion.mpr ⟨toEmpiricalL2 x (rep (bucket f)), mem_iUnion.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb_mem), ?_⟩⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ hε_pos.le]
      exact hbucket_dist f hf (rep (bucket f)) (hrep_mem _ hb_mem).1 (hrep_mem _ hb_mem).2.symm
    have hcov_enat : Metric.coveringNumber (Real.toNNReal ε) A ≤ (C.card : ℕ∞) := by
      simpa only [Set.encard_coe_eq_coe_finsetCard] using hC_cov.coveringNumber_le_encard hC_sub
    have hcov_nat : (Metric.coveringNumber (Real.toNNReal ε) A).toNat ≤ C.card := by
      simpa using ENat.toNat_le_toNat hcov_enat (ENat.natCast_ne_top C.card)
    have hC_card : C.card ≤ k :=
      Finset.card_image_le.trans ((Finset.card_le_univ B_img).trans_eq (Fintype.card_fin k))
    exact ((Nat.cast_le.mpr (hcov_nat.trans hC_card))).trans hk_le
  have hlog_bound : ∀ ε ∈ Set.Ioc (0 : ℝ) M,
      √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤
        2 * √M * ε ^ (-(1 / 2 : ℝ)) := fun ε ⟨hε_pos, hε_le⟩ ↦ by
    have hcov_pos : (1 : ℝ) ≤ (Metric.coveringNumber (Real.toNNReal ε) A).toNat := by
      have h0A : toEmpiricalL2 x (0 : α → ℝ) ∈ A := ⟨0, Finset.mem_coe.mpr h0_mem, rfl⟩
      have hpos' : 0 < Metric.coveringNumber (Real.toNNReal ε) A :=
        Metric.coveringNumber_pos_iff.mpr ⟨_, h0A⟩
      have hnt : Metric.coveringNumber (Real.toNNReal ε) A ≠ ⊤ :=
        ((Metric.coveringNumber_le_encard_self A).trans_lt (Set.encard_lt_top_iff.mpr hA_fin)).ne
      have hnat_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) A).toNat :=
        Nat.pos_of_ne_zero fun h0 ↦ hpos'.ne'
          ((ENat.natCast_toNat hnt).symm.trans (by rw [h0]; rfl))
      exact_mod_cast hnat_pos
    have hle_sq : 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤
        (2 * M / ε) ^ 2 := by
      have h1 := hcov_bound ε hε_pos hε_le
      calc 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)
          ≤ 2 * (2 * (M / ε) ^ 2) := mul_le_mul_of_nonneg_left h1 zero_le_two
        _ = (2 * M / ε) ^ 2 := by ring
    have hlog_pos : 0 < 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) := by linarith
    have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
        4 * M / ε := by
      calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
          ≤ Real.log ((2 * M / ε) ^ 2) := Real.log_le_log hlog_pos hle_sq
        _ = 2 * Real.log (2 * M / ε) := by rw [Real.log_pow]; ring
        _ ≤ 2 * (2 * M / ε - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) zero_le_two
        _ = 4 * M / ε - 2 := by ring
        _ ≤ 4 * M / ε := by linarith
    have hsqrt_inv : √(ε⁻¹) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hε_pos.le]
    have hrhs_eq : √(4 * M / ε) = 2 * √M * ε ^ (-(1 / 2 : ℝ)) := by
      rw [show 4 * M / ε = 4 * M * ε⁻¹ by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two, hsqrt_inv]
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq hrhs_eq
  have hint_lhs : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))))
      (Ioc 0 M) volume :=
    integrableOn_absDudleyEntropyIntegrand_of_finite hA_fin M
  have hint_rhs_iv : IntervalIntegrable (fun ε : ℝ ↦ 2 * √M * ε ^ (-(1 / 2 : ℝ))) volume 0 M :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  have hint_rhs : IntegrableOn (fun ε : ℝ ↦ 2 * √M * ε ^ (-(1 / 2 : ℝ))) (Ioc 0 M) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp hint_rhs_iv
  have hdud_le : absDudleyEntropyIntegral M A ≤ 4 * M := by
    rw [absDudleyEntropyIntegral_def]
    have hmono_int := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hlog_bound
    refine hmono_int.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hM_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
    calc 2 * √M * (√M / (1 / 2 : ℝ)) = 4 * (√M * √M) := by ring
      _ = 4 * M := by rw [Real.mul_self_sqrt hM_pos.le]
  calc absEmpiricalRademacherComplexity (S : Set (α → ℝ)) x
      ≤ absEmpiricalRademacherComplexity (S₀ : Set (α → ℝ)) x := hmono
    _ ≤ 12 / √(m : ℝ) * absDudleyEntropyIntegral M A := hdud
    _ ≤ 12 / √(m : ℝ) * (4 * M) :=
        mul_le_mul_of_nonneg_left hdud_le (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 48 * M / √(m : ℝ) := by ring

/-- $O(M / \sqrt{m})$ bound on `absEmpiricalRademacherComplexity` for pointwise chains bounded
in `[0, M]` admitting a countable pointwise-dense subclass. -/
theorem absEmpiricalRademacherComplexity_antitone_le {α : Type*} {m : ℕ} (hm : 0 < m)
    (x : Fin m → α) {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, f a ∈ Icc (0 : ℝ) M)
    (hchain : ∀ f ∈ ℱ, ∀ g ∈ ℱ, (∀ a : α, f a ≤ g a) ∨ (∀ a : α, g a ≤ f a)) :
    absEmpiricalRademacherComplexity ℱ x ≤ 48 * M / √(m : ℝ) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp only [absEmpiricalRademacherComplexity_empty]
    positivity
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hbdd_abs : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M := fun f hf z ↦
    abs_le.mpr ⟨by linarith [(hbdd f hf z).1], (hbdd f hf z).2⟩
  rw [absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_abs hlim]
  have hne₀ : ℱ₀.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hℱ
    obtain ⟨u, hu, _⟩ := hlim f₀ hf₀
    exact ⟨u 0, hu 0⟩
  rcases ℱ₀.eq_empty_or_nonempty with rfl | _
  · simp only [absEmpiricalRademacherComplexity_empty]
    positivity
  obtain ⟨u, hu_range⟩ := hcnt.exists_eq_range hne₀
  let S : ℕ → Finset (α → ℝ) := fun N ↦ (Finset.range (N + 1)).image u
  have hS_sub : ∀ N, (S N : Set (α → ℝ)) ⊆ ℱ₀ := fun N f hf ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    rw [hu_range]
    exact mem_range_self k
  have hS_bound : ∀ N, absEmpiricalRademacherComplexity (S N : Set (α → ℝ)) x ≤
      48 * M / √(m : ℝ) := fun N ↦
    antitone_absEmpiricalRademacherComplexity_finset_le hm x hM
      (fun f hf ↦ hbdd f (hsub (hS_sub N hf)))
      (fun f hf g hg ↦ hchain f (hsub (hS_sub N hf)) g (hsub (hS_sub N hg)))
  let _ := Classical.decEq (Fin m)
  rw [absEmpiricalRademacherComplexity_def]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin m → ℤˣ, ∃ f ∈ ℱ₀,
      sSup ((fun g : α → ℝ ↦ |((Fintype.card (Fin m) : ℕ) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) '' ℱ₀) - η <
        |((Fintype.card (Fin m) : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)| := fun ε ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne₀.image _) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_lt using hex
  have hidx : ∀ ε, ∃ k : ℕ, u k = f ε := fun ε ↦ by
    have hmem : f ε ∈ Set.range u := hu_range ▸ hf_mem ε
    exact hmem
  choose k hk_eq using hidx
  let N : ℕ := Finset.univ.sup k
  have hf_in_SN : ∀ ε, f ε ∈ S N := fun ε ↦ Finset.mem_image.mpr
    ⟨k ε, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ ε))), hk_eq ε⟩
  have hlhs :
      (𝔼 ε : Fin m → ℤˣ, sSup ((fun g : α → ℝ ↦ |((Fintype.card (Fin m) : ℕ) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * g (x i)|) '' ℱ₀)) - η ≤
        absEmpiricalRademacherComplexity (S N : Set (α → ℝ)) x := by
    rw [absEmpiricalRademacherComplexity_def,
      ← Finset.expect_const (s := (Finset.univ : Finset (Fin m → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    exact le_csSup
      (bddAbove_abs_rad_sum (fun g hg ↦ hbdd_abs g (hsub (hS_sub N (Finset.mem_coe.mp hg)))) x ε)
      ⟨f ε, Finset.mem_coe.mpr (hf_in_SN ε), rfl⟩
  linarith [hlhs.trans (hS_bound N)]

/-- Population $O(M / \sqrt{m})$ bound on `absPopulationRademacherComplexity` for measurable
pointwise chains bounded in `[0, M]` admitting a countable pointwise-dense subclass. -/
theorem absPopulationRademacherComplexity_antitone_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ a : α, f a ∈ Icc (0 : ℝ) M)
    (hchain : ∀ f ∈ ℱ, ∀ g ∈ ℱ, (∀ a : α, f a ≤ g a) ∨ (∀ a : α, g a ≤ f a)) :
    absPopulationRademacherComplexity (Fin m) P ℱ ≤ 48 * M / √(m : ℝ) := by
  rcases hsep with ⟨ℱ₀, hsub, hcnt, hlim⟩
  have hsep' : HasCountablePointwiseDense ℱ := ⟨ℱ₀, hsub, hcnt, hlim⟩
  have hbdd_abs : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M := fun f hf z ↦
    abs_le.mpr ⟨by linarith [(hbdd f hf z).1], (hbdd f hf z).2⟩
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin m) hsub hbdd_abs hlim,
    absPopulationRademacherComplexity_def]
  have hint : Integrable (absEmpiricalRademacherComplexity ℱ₀) (Measure.pi fun _ : Fin m ↦ P) :=
    integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf))
      hM (fun f hf ↦ hbdd_abs f (hsub hf))
  calc ∫ x : Fin m → α, absEmpiricalRademacherComplexity ℱ₀ x ∂Measure.pi (fun _ : Fin m ↦ P)
      ≤ ∫ _x : Fin m → α, (48 * M / √(m : ℝ)) ∂Measure.pi (fun _ : Fin m ↦ P) :=
        integral_mono hint (integrable_const _) fun x ↦ by
          rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_abs hlim x]
          exact absEmpiricalRademacherComplexity_antitone_le hm x hsep' hM hbdd hchain
    _ = 48 * M / √(m : ℝ) := by simp

/-- Countable pointwise-dense subclass property for strict-threshold antitone weighted classes
`z ↦ if lam * c z.1 < r z then w z.1 else 0` (`lam ≥ 0`) when `0 ≤ c`. -/
theorem hasCountablePointwiseDense_antitone_gt_mul {α : Type*}
    (c w : α → ℝ) (r : α × ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) :
    HasCountablePointwiseDense
      {g : α × ℝ → ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
        g = fun z ↦ if lam * c z.1 < r z then w z.1 else 0} := by
  let gfn : ℝ → α × ℝ → ℝ := fun lam z ↦ if lam * c z.1 < r z then w z.1 else 0
  let ℱ₀ : Set (α × ℝ → ℝ) := (fun q : {q : ℚ // 0 ≤ q} ↦ gfn (q : ℝ)) '' univ
  refine ⟨ℱ₀, ?_, (Set.countable_univ.image _), ?_⟩
  · rintro _ ⟨⟨q, hq⟩, _, rfl⟩
    exact ⟨q, Rat.cast_nonneg.mpr hq, rfl⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    have hex : ∀ k : ℕ, ∃ q : ℚ, lam < (q : ℝ) ∧ (q : ℝ) < lam + 1 / ((k : ℝ) + 1) := fun k ↦
      exists_rat_btwn (lt_add_of_pos_right lam (one_div_pos.mpr (by positivity)))
    choose q hq_gt hq_lt using hex
    have hq_nn : ∀ k, (0 : ℚ) ≤ q k := fun k ↦
      Rat.cast_nonneg.mp (hlam.trans (hq_gt k).le)
    refine ⟨fun k ↦ gfn (q k : ℝ), fun k ↦ ⟨⟨q k, hq_nn k⟩, trivial, rfl⟩, fun z ↦ ?_⟩
    by_cases hlt : lam * c z.1 < r z
    · rcases eq_or_lt_of_le (hc z.1) with h0 | hc_pos
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp [gfn]
        simp [← h0]
      · have hev : ∃ K : ℕ, ∀ k ≥ K, (q k : ℝ) * c z.1 < r z := by
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hc_pos)
          refine ⟨K, fun k hk ↦ ?_⟩
          have hk1 : 1 / ((k : ℝ) + 1) < (r z - lam * c z.1) / c z.1 :=
            lt_of_le_of_lt
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)) hK
          have hq_diff : (q k : ℝ) - lam < (r z - lam * c z.1) / c z.1 :=
            lt_trans (by linarith [hq_lt k]) hk1
          have hmul := (lt_div_iff₀ hc_pos).mp hq_diff
          linarith
        obtain ⟨K, hK⟩ := hev
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ by
          dsimp [gfn]
          simp [hlt, hK k hk]⟩)
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have hge : r z ≤ (q k : ℝ) * c z.1 :=
        (not_lt.mp hlt).trans (mul_le_mul_of_nonneg_right (hq_gt k).le (hc z.1))
      dsimp [gfn]
      simp [not_lt.mpr hge, hlt]

/-- Countable pointwise-dense subclass property for non-strict-threshold antitone classes
`z ↦ if lam * c z.1 ≤ r z then 1 else 0` (`lam ≥ 0`) when `0 ≤ c`. -/
theorem hasCountablePointwiseDense_antitone_ge_mul {α : Type*}
    (c : α → ℝ) (r : α × ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) :
    HasCountablePointwiseDense
      {g : α × ℝ → ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
        g = fun z ↦ if lam * c z.1 ≤ r z then (1 : ℝ) else 0} := by
  let gfn : ℝ → α × ℝ → ℝ := fun lam z ↦ if lam * c z.1 ≤ r z then (1 : ℝ) else 0
  let ℱ₀ : Set (α × ℝ → ℝ) := (fun q : {q : ℚ // 0 ≤ q} ↦ gfn (q : ℝ)) '' univ
  refine ⟨ℱ₀, ?_, (Set.countable_univ.image _), ?_⟩
  · rintro _ ⟨⟨q, hq⟩, _, rfl⟩
    exact ⟨q, Rat.cast_nonneg.mpr hq, rfl⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · exact ⟨fun _ ↦ gfn (0 : ℚ), fun _ ↦ ⟨⟨0, le_rfl⟩, trivial, rfl⟩,
        fun _ ↦ by simp [gfn]⟩
    · have hex : ∀ k : ℕ, ∃ q : ℚ,
          max 0 (lam - 1 / ((k : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < lam := fun k ↦
        exists_rat_btwn (max_lt hlam_pos (sub_lt_self lam (one_div_pos.mpr (by positivity))))
      choose q hq_gt hq_lt using hex
      have hq_nn : ∀ k, (0 : ℚ) ≤ q k := fun k ↦
        Rat.cast_nonneg.mp ((le_max_left 0 _).trans (hq_gt k).le)
      refine ⟨fun k ↦ gfn (q k : ℝ), fun k ↦ ⟨⟨q k, hq_nn k⟩, trivial, rfl⟩, fun z ↦ ?_⟩
      by_cases hle : lam * c z.1 ≤ r z
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hqle : (q k : ℝ) * c z.1 ≤ r z :=
          (mul_le_mul_of_nonneg_right (hq_lt k).le (hc z.1)).trans hle
        dsimp [gfn]
        simp [hle, hqle]
      · have hlt : r z < lam * c z.1 := not_le.mp hle
        rcases eq_or_lt_of_le (hc z.1) with h0 | hc_pos
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp [gfn]
          simp [← h0]
        · have hev : ∃ K : ℕ, ∀ k ≥ K, r z < (q k : ℝ) * c z.1 := by
            obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hc_pos)
            refine ⟨K, fun k hk ↦ ?_⟩
            have hk1 : 1 / ((k : ℝ) + 1) < (lam * c z.1 - r z) / c z.1 :=
              lt_of_le_of_lt
                (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk))
                hK
            have hq_lo : lam - 1 / ((k : ℝ) + 1) < (q k : ℝ) :=
              lt_of_le_of_lt (le_max_right _ _) (hq_gt k)
            have hdiff : lam - (q k : ℝ) < (lam * c z.1 - r z) / c z.1 := by linarith
            have hmul := (lt_div_iff₀ hc_pos).mp hdiff
            linarith
          obtain ⟨K, hK⟩ := hev
          exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ by
            dsimp [gfn]
            simp [hle, not_le.mpr (hK k hk)]⟩)

end AntitoneDudley

end

end Papers.arxiv_2405_10302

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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2405_10302.Defs

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Shrinkage Measurability, Conditioning, Tie-Free Sandwiches, and Binomial Chernoff

Measurability, product-measure conditioning, almost-sure tie avoidance, empirical shrinkage
level bounds, and multiplicative Binomial Chernoff bounds supporting the coverage and
shrinkage-level theorems in `DensityRatioCoverage.lean` and `OptimalTransport.lean`.

## Main declarations

- `Papers.«arxiv-2405.10302».measurable_alg1ShrinkageLevel`,
  `Papers.«arxiv-2405.10302».measurable_alg2ShrinkageLevel`: Borel measurability of the Step 2
  shrinkage levels $\hat{\lambda}(\alpha)$ via countable rational monotonicity exhaustion.
- `Papers.«arxiv-2405.10302».measureReal_prod_le_of_ae_slice_le`,
  `Papers.«arxiv-2405.10302».measureReal_prod_ge_of_ae_slice_ge`: Fubini/Tonelli conditioning on
  product probability spaces.
- `Papers.«arxiv-2405.10302».ae_no_ties_div`,
  `Papers.«arxiv-2405.10302».ae_pos_resSq`: almost-sure positivity and tie-free ratio properties
  under atomless conditional squared residuals.
- `Papers.«arxiv-2405.10302».alg1Shrinkage_empirical_sandwich`,
  `Papers.«arxiv-2405.10302».alg2Shrinkage_empirical_sandwich`: deterministic empirical shrinkage
  sandwiches on tie-free calibration samples.
- `Papers.«arxiv-2405.10302».binomial_ge_alpha_le_exp_universal`,
  `Papers.«arxiv-2405.10302».binomial_ge_alpha_le_exp_div_three_of_le_two_mul`: multiplicative
  Binomial Chernoff bounds for i.i.d. indicators.

## Source correspondence

Supports `Appendix.tex:76-565` (for `DensityRatioCoverage.lean` and `OptimalTransport.lean`).

See `README.md ## Formalization Notes` for details on conditional atomlessness, the `W' / (n_S / 2)`
step size, the `p < α ≤ 2 p` Chernoff regime, and the left-continuous `alg2ShrinkageLevel`
empirical sandwich `α ≤ G ≤ α + 1/m`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2405_10302

public section

/-! ### 1. Measurability of Step 2 Shrinkage Levels -/

section ShrinkageMeasurability

private lemma sInf_Ioi_antitone_le_iff {G : ℝ → ℝ} (hG : Antitone G) (α_cov t : ℝ) (ht : 0 ≤ t) :
    sInf {lam : ℝ | 0 ≤ lam ∧ G lam ≤ α_cov} ≤ t ↔
      (¬ ∃ n : ℕ, G (n : ℝ) ≤ α_cov) ∨ ∀ k : ℕ, G (t + 1 / ((k : ℝ) + 1)) ≤ α_cov := by
  let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ G lam ≤ α_cov}
  have hS_ne : S.Nonempty ↔ ∃ n : ℕ, G (n : ℝ) ≤ α_cov := by
    constructor
    · rintro ⟨lam, _, hlam⟩
      obtain ⟨n, hn⟩ := exists_nat_ge lam
      exact ⟨n, (hG hn).trans hlam⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Nat.cast_nonneg n, hn⟩
  constructor
  · intro hs
    by_cases hne : S.Nonempty
    · refine Or.inr fun k ↦ ?_
      have hlt : sInf S < t + 1 / ((k : ℝ) + 1) :=
        lt_of_le_of_lt hs (lt_add_of_pos_right t (by positivity))
      obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne hlt
      exact (hG hlam_lt.le).trans hlam_mem.2
    · exact Or.inl (hS_ne.not.mp hne)
  · rintro (hne | hforall)
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (hS_ne.not.mpr hne)
      change sInf S ≤ t
      rw [hS_empty, Real.sInf_empty]
      exact ht
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hmem : t + 1 / ((k : ℝ) + 1) ∈ S := ⟨by positivity, hforall k⟩
      have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
      exact (csInf_le hbdd hmem).trans (by linarith)

private lemma sInf_pos_antitone_le_iff {G : ℝ → ℝ} (hG : Antitone G) (α_cov t : ℝ) (ht : 0 ≤ t) :
    sInf {lam : ℝ | 0 < lam ∧ G lam ≤ α_cov} ≤ t ↔
      (¬ ∃ n : ℕ, 0 < n ∧ G (n : ℝ) ≤ α_cov) ∨ ∀ k : ℕ, G (t + 1 / ((k : ℝ) + 1)) ≤ α_cov := by
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ G lam ≤ α_cov}
  have hS_ne : S.Nonempty ↔ ∃ n : ℕ, 0 < n ∧ G (n : ℝ) ≤ α_cov := by
    constructor
    · rintro ⟨lam, hlam_pos, hlam⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max 1 lam)
      have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left 1 lam).trans hn
      exact ⟨n, hn1, (hG ((le_max_right 1 lam).trans hn)).trans hlam⟩
    · rintro ⟨n, hn, hn_le⟩
      exact ⟨n, Nat.cast_pos.mpr hn, hn_le⟩
  constructor
  · intro hs
    by_cases hne : S.Nonempty
    · refine Or.inr fun k ↦ ?_
      have hlt : sInf S < t + 1 / ((k : ℝ) + 1) :=
        lt_of_le_of_lt hs (lt_add_of_pos_right t (by positivity))
      obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne hlt
      exact (hG hlam_lt.le).trans hlam_mem.2
    · exact Or.inl (hS_ne.not.mp hne)
  · rintro (hne | hforall)
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (hS_ne.not.mpr hne)
      change sInf S ≤ t
      rw [hS_empty, Real.sInf_empty]
      exact ht
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hmem : t + 1 / ((k : ℝ) + 1) ∈ S := ⟨by positivity, hforall k⟩
      have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
      exact (csInf_le hbdd hmem).trans (by linarith)

/-- Borel measurability of `alg1ShrinkageLevel` as a function of the calibration sample `dS2`
when `m₀`, `wHat`, and `fInit` are measurable and `wHat ≥ 0`, `fInit ≥ 0`. -/
theorem measurable_alg1ShrinkageLevel {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {m₀ wHat fInit : α → ℝ} (hm₀ : Measurable m₀) (hw : Measurable wHat)
    (hf : Measurable fInit) (hw_nn : ∀ x, 0 ≤ wHat x) (hf_nn : ∀ x, 0 ≤ fInit x)
    (α_cov : ℝ) :
    Measurable (fun dS2 : κ → α × ℝ ↦ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · let F : (κ → α × ℝ) → ℝ → ℝ := fun dS2 lam ↦
      empiricalExpectation dS2 (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0)
    have hF_meas : ∀ lam : ℝ, Measurable (fun dS2 ↦ F dS2 lam) := fun lam ↦ by
      refine measurable_empiricalExpectation ?_
      exact Measurable.ite
        (measurableSet_lt (measurable_const.mul (hf.comp measurable_fst)) (measurable_resSq hm₀))
        (hw.comp measurable_fst) measurable_const
    have hF_anti : ∀ dS2, Antitone (F dS2) := fun dS2 a b hab ↦
      empiricalExpectation_mono fun i ↦ by
        split_ifs with hb ha ha
        · exact le_rfl
        · exact False.elim (ha ((mul_le_mul_of_nonneg_right hab (hf_nn _)).trans_lt hb))
        · exact hw_nn _
        · exact le_rfl
    have hpre :
        (fun dS2 : κ → α × ℝ ↦ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2) ⁻¹' Iic t =
          (⋃ n : ℕ, {dS2 | F dS2 (n : ℝ) ≤ α_cov})ᶜ ∪
            ⋂ k : ℕ, {dS2 | F dS2 (t + 1 / ((k : ℝ) + 1)) ≤ α_cov} := by
      ext dS2
      simp only [mem_preimage, mem_Iic, alg1ShrinkageLevel_def, mem_union, mem_compl_iff,
        mem_iUnion, mem_iInter, mem_ofPred_eq]
      exact sInf_Ioi_antitone_le_iff (hF_anti dS2) α_cov t ht
    rw [hpre]
    exact ((MeasurableSet.iUnion fun n : ℕ ↦
      (hF_meas (n : ℝ)) measurableSet_Iic).compl).union
      (MeasurableSet.iInter fun k : ℕ ↦ (hF_meas _) measurableSet_Iic)
  · have hemp :
        (fun dS2 : κ → α × ℝ ↦ alg1ShrinkageLevel m₀ wHat α_cov fInit dS2) ⁻¹' Iic t = ∅ := by
      ext dS2
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (alg1ShrinkageLevel_nonneg _ _ _ _ _)
    rw [hemp]
    exact MeasurableSet.empty

/-- Borel measurability of `alg2ShrinkageLevel` as a function of the calibration sample `dS2`
when `m₀` and `fInit` are measurable, `δ ≥ 0`, and `fInit ≥ 0`. -/
theorem measurable_alg2ShrinkageLevel {β κ : Type*} [MeasurableSpace β] [Fintype κ]
    {m₀ fInit : β → ℝ} (hm₀ : Measurable m₀) (hf : Measurable fInit)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf_nn : ∀ x, 0 ≤ fInit x) (α_cov : ℝ) :
    Measurable (fun dS2 : κ → β × ℝ ↦ alg2ShrinkageLevel m₀ δ α_cov fInit dS2) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · let G : (κ → β × ℝ) → ℝ → ℝ := fun dS2 lam ↦
      empiricalExpectation dS2
        (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0)
    have hG_meas : ∀ lam : ℝ, Measurable (fun dS2 ↦ G dS2 lam) := fun lam ↦ by
      refine measurable_empiricalExpectation ?_
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul ((hf.comp measurable_fst).add measurable_const))
          (measurable_resSq hm₀))
        measurable_const measurable_const
    have hG_anti : ∀ dS2, Antitone (G dS2) := fun dS2 a b hab ↦
      empiricalExpectation_mono fun i ↦ by
        split_ifs with hb ha ha
        · exact le_rfl
        · exact False.elim (ha ((mul_le_mul_of_nonneg_right hab
            (add_nonneg (hf_nn _) hδ)).trans hb))
        · exact zero_le_one
        · exact le_rfl
    have hpre :
        (fun dS2 : κ → β × ℝ ↦ alg2ShrinkageLevel m₀ δ α_cov fInit dS2) ⁻¹' Iic t =
          (⋃ n : ℕ, ⋃ (_ : 0 < n), {dS2 | G dS2 (n : ℝ) ≤ α_cov})ᶜ ∪
            ⋂ k : ℕ, {dS2 | G dS2 (t + 1 / ((k : ℝ) + 1)) ≤ α_cov} := by
      ext dS2
      simp only [mem_preimage, mem_Iic, alg2ShrinkageLevel_def, mem_union, mem_compl_iff,
        mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
      exact sInf_pos_antitone_le_iff (hG_anti dS2) α_cov t ht
    rw [hpre]
    exact ((MeasurableSet.iUnion fun n : ℕ ↦
      MeasurableSet.iUnion fun _ : 0 < n ↦ (hG_meas (n : ℝ)) measurableSet_Iic).compl).union
      (MeasurableSet.iInter fun k : ℕ ↦ (hG_meas _) measurableSet_Iic)
  · have hemp :
        (fun dS2 : κ → β × ℝ ↦ alg2ShrinkageLevel m₀ δ α_cov fInit dS2) ⁻¹' Iic t = ∅ := by
      ext dS2
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (alg2ShrinkageLevel_nonneg _ _ _ _ _)
    rw [hemp]
    exact MeasurableSet.empty

end ShrinkageMeasurability

/-! ### 2. Product-Measure Conditioning and Almost-Sure Tie Avoidance -/

section ConditioningAndTies

/-- Fubini/Tonelli conditioning upper bound on a product probability measure. -/
theorem measureReal_prod_le_of_ae_slice_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) {q : ℝ} (hq : 0 ≤ q)
    (hslice : ∀ᵐ ω₁ ∂μ₁, μ₂.real {ω₂ : Ω₂ | (ω₁, ω₂) ∈ E} ≤ q) :
    (μ₁.prod μ₂).real E ≤ q := by
  have hprod_le : (μ₁.prod μ₂) E ≤ ENNReal.ofReal q := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal q ∂μ₁ := by
          refine lintegral_mono_ae (hslice.mono fun ω₁ hω₁ ↦ ?_)
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ₂ (Prod.mk ω₁ ⁻¹' E))]
          exact ENNReal.ofReal_le_ofReal hω₁
      _ = ENNReal.ofReal q := by simp
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq (ENNReal.toReal_ofReal hq)

/-- Fubini/Tonelli conditioning lower bound on a product probability measure. -/
theorem measureReal_prod_ge_of_ae_slice_ge {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) {q : ℝ}
    (hslice : ∀ᵐ ω₁ ∂μ₁, q ≤ μ₂.real {ω₂ : Ω₂ | (ω₁, ω₂) ∈ E}) :
    q ≤ (μ₁.prod μ₂).real E := by
  have hcompl : (μ₁.prod μ₂).real Eᶜ ≤ 1 - q := by
    have h1 : ∀ᵐ ω₁ ∂μ₁, μ₂.real {ω₂ : Ω₂ | (ω₁, ω₂) ∈ Eᶜ} ≤ 1 - q :=
      hslice.mono fun ω₁ hω₁ ↦ by
        have hsec : MeasurableSet {ω₂ : Ω₂ | (ω₁, ω₂) ∈ E} := hE.preimage measurable_prodMk_left
        rw [show {ω₂ : Ω₂ | (ω₁, ω₂) ∈ Eᶜ} = {ω₂ : Ω₂ | (ω₁, ω₂) ∈ E}ᶜ from rfl,
          measureReal_compl hsec, probReal_univ]
        linarith
    have hq1 : 0 ≤ 1 - q := by
      have : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure μ₁
      obtain ⟨ω₁, hω₁⟩ := hslice.exists
      have := measureReal_le_one (μ := μ₂) (s := {ω₂ : Ω₂ | (ω₁, ω₂) ∈ E})
      linarith
    exact measureReal_prod_le_of_ae_slice_le hE.compl hq1 h1
  rw [measureReal_compl hE, probReal_univ] at hcompl
  linarith

/-- Under conditional atomlessness of `(Y - m₀(X))^2` given `X`, `(Y - m₀(X))^2 = c` has
source probability zero for every `c ≥ 0`. -/
theorem measure_resSq_eq_const_eq_zero {α : Type*} [MeasurableSpace α]
    {P_S : Measure (α × ℝ)} [IsProbabilityMeasure P_S] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ) {m₀ : α → ℝ} (hm₀ : Measurable m₀)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (c : ℝ) (hc : 0 ≤ c) :
    P_S {z : α × ℝ | resSq m₀ z = c} = 0 := by
  have hE : MeasurableSet {z : α × ℝ | resSq m₀ z = c} :=
    measurableSet_eq_fun (measurable_resSq hm₀) measurable_const
  rw [hcomp, Measure.compProd_apply hE]
  refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
  · exact (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
  · filter_upwards [hatom] with x hx
    have hx' : (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0 := hx c hc
    have hpre : Prod.mk x ⁻¹' {z : α × ℝ | resSq m₀ z = c} = {y : ℝ | (y - m₀ x) ^ 2 = c} := by
      ext y
      simp [resSq_apply]
    rw [hpre]
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hx'
    exact hx'.resolve_right (measure_ne_top _ _)

/-- Under conditional atomlessness of `(Y - m₀(X))^2` given `X`, all i.i.d. sample residuals
are strictly positive almost surely. -/
theorem ae_pos_resSq {α : Type*} [MeasurableSpace α] {P_S : Measure (α × ℝ)}
    [IsProbabilityMeasure P_S] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ) {m₀ : α → ℝ} (hm₀ : Measurable m₀)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (m : ℕ) :
    ∀ᵐ dS2 ∂(Measure.pi fun _ : Fin m ↦ P_S), ∀ i : Fin m, 0 < resSq m₀ (dS2 i) := by
  have hzero : P_S {z : α × ℝ | resSq m₀ z = 0} = 0 :=
    measure_resSq_eq_const_eq_zero hcomp hm₀ hatom 0 le_rfl
  have hae : ∀ᵐ z ∂P_S, 0 < resSq m₀ z := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    exact le_antisymm (not_lt.mp hz) (resSq_nonneg m₀ z)
  exact ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin m ↦ P_S) i).map_eq.symm ▸ hae)

/-- Under conditional atomlessness of `(Y - m₀(X))^2` given `X` and a positive measurable
denominator `c > 0`, i.i.d. samples almost surely have no ratio ties
`resSq m₀ (dS2 i) / c (dS2 i).1 = resSq m₀ (dS2 j) / c (dS2 j).1` for `i ≠ j`. -/
theorem ae_no_ties_div {α : Type*} [MeasurableSpace α] {P_S : Measure (α × ℝ)}
    [IsProbabilityMeasure P_S] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ) {m₀ c : α → ℝ} (hm₀ : Measurable m₀)
    (hc : Measurable c) (hc_pos : ∀ x, 0 < c x)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ r : ℝ, 0 ≤ r →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = r} = 0)
    (m : ℕ) :
    ∀ᵐ dS2 ∂(Measure.pi fun _ : Fin m ↦ P_S), ∀ i j : Fin m, i ≠ j →
      resSq m₀ (dS2 i) / c (dS2 i).1 ≠ resSq m₀ (dS2 j) / c (dS2 j).1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ hne ↦ False.elim (hne hij)
  have hprod_pair : (P_S.prod P_S)
      {p : (α × ℝ) × (α × ℝ) | resSq m₀ p.1 / c p.1.1 = resSq m₀ p.2 / c p.2.1} = 0 := by
    have hE : MeasurableSet
        {p : (α × ℝ) × (α × ℝ) | resSq m₀ p.1 / c p.1.1 = resSq m₀ p.2 / c p.2.1} :=
      measurableSet_eq_fun
        (((measurable_resSq hm₀).div (hc.comp measurable_fst)).comp measurable_fst)
        (((measurable_resSq hm₀).div (hc.comp measurable_fst)).comp measurable_snd)
    rw [Measure.prod_apply_symm hE]
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · exact (measurable_measure_prodMk_right hE).aemeasurable
    · refine ae_of_all P_S fun z₂ ↦ ?_
      let q : ℝ := resSq m₀ z₂ / c z₂.1
      have hq_nn : 0 ≤ q := div_nonneg (resSq_nonneg m₀ z₂) (hc_pos z₂.1).le
      have hE₁ : MeasurableSet {z₁ : α × ℝ | resSq m₀ z₁ = q * c z₁.1} :=
        measurableSet_eq_fun (measurable_resSq hm₀)
          (measurable_const.mul (hc.comp measurable_fst))
      have hz₁_null : P_S {z₁ : α × ℝ | resSq m₀ z₁ = q * c z₁.1} = 0 := by
        rw [hcomp, Measure.compProd_apply hE₁]
        refine lintegral_eq_zero_iff'
          (Kernel.measurable_kernel_prodMk_left hE₁).aemeasurable |>.mpr ?_
        filter_upwards [hatom] with x hx
        have hxc := hx (q * c x) (mul_nonneg hq_nn (hc_pos x).le)
        have hpre : Prod.mk x ⁻¹' {z₁ : α × ℝ | resSq m₀ z₁ = q * c z₁.1} =
            {y : ℝ | (y - m₀ x) ^ 2 = q * c x} := by
          ext y
          simp [resSq_apply]
        rw [hpre]
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hxc
        exact hxc.resolve_right (measure_ne_top _ _)
      have hpre_eq : (fun x ↦ (x, z₂)) ⁻¹'
          {p : (α × ℝ) × (α × ℝ) | resSq m₀ p.1 / c p.1.1 = resSq m₀ p.2 / c p.2.1} =
          {z₁ : α × ℝ | resSq m₀ z₁ = q * c z₁.1} := by
        ext z₁
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, q, div_eq_iff (hc_pos z₁.1).ne']
      change P_S ((fun x ↦ (x, z₂)) ⁻¹'
        {p : (α × ℝ) × (α × ℝ) | resSq m₀ p.1 / c p.1.1 = resSq m₀ p.2 / c p.2.1}) = 0
      rw [hpre_eq]
      exact hz₁_null
  let emb : Fin 2 ↪ Fin m := ⟨![i, j], fun a b h ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hij h)
    · exact False.elim (hij h.symm)
    · rfl⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ P_S) emb
  have hmp2 := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ P_S)
  have hmp_comp : MeasurePreserving (fun dS2 : Fin m → α × ℝ ↦ (dS2 i, dS2 j))
      (Measure.pi fun _ : Fin m ↦ P_S) (P_S.prod P_S) :=
    hmp2.comp hmp
  have hae2 : ∀ᵐ p : (α × ℝ) × (α × ℝ) ∂(P_S.prod P_S),
      resSq m₀ p.1 / c p.1.1 ≠ resSq m₀ p.2 / c p.2.1 := by
    rw [ae_iff]
    simpa only [not_not] using hprod_pair
  have hae_m : ∀ᵐ dS2 ∂(Measure.pi fun _ : Fin m ↦ P_S),
      resSq m₀ (dS2 i) / c (dS2 i).1 ≠ resSq m₀ (dS2 j) / c (dS2 j).1 :=
    ae_of_ae_map hmp_comp.measurable.aemeasurable (hmp_comp.map_eq.symm ▸ hae2)
  exact hae_m.mono fun _ hd _ ↦ hd

end ConditioningAndTies

/-! ### 3. Empirical Shrinkage Level Sandwiches -/

section ShrinkageSandwiches

/-- On a sample with positive `fInit` and no ratio ties, `alg1ShrinkageLevel` achieves
`F(λ*) ≤ α_cov` and either `λ* = 0` or `α_cov - W' / m ≤ F(λ*)`. -/
theorem alg1Shrinkage_empirical_sandwich {α : Type*} {m : ℕ} (hm : 0 < m)
    {m₀ wHat fInit : α → ℝ} {W' α_cov : ℝ} {dS2 : Fin m → α × ℝ}
    (hw_nn : ∀ x, 0 ≤ wHat x) (hw_le : ∀ x, wHat x ≤ W')
    (hf_pos : ∀ i, 0 < fInit (dS2 i).1) (hα_nn : 0 ≤ α_cov)
    (hties : ∀ i j : Fin m, i ≠ j →
      resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1) :
    let lamStar := alg1ShrinkageLevel m₀ wHat α_cov fInit dS2
    let F := empiricalExpectation dS2
      (fun z ↦ if lamStar * fInit z.1 < resSq m₀ z then wHat z.1 else 0)
    F ≤ α_cov ∧ (lamStar = 0 ∨ α_cov - W' / (m : ℝ) ≤ F) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hW'_nn : 0 ≤ W' := (hw_nn (dS2 ⟨0, hm⟩).1).trans (hw_le (dS2 ⟨0, hm⟩).1)
  intro lamStar F
  let Ffn : ℝ → ℝ := fun lam ↦
    empiricalExpectation dS2 (fun z ↦ if lam * fInit z.1 < resSq m₀ z then wHat z.1 else 0)
  let r : Fin m → ℝ := fun i ↦ resSq m₀ (dS2 i) / fInit (dS2 i).1
  have hlt_iff : ∀ lam : ℝ, ∀ i : Fin m,
      lam * fInit (dS2 i).1 < resSq m₀ (dS2 i) ↔ lam < r i := fun lam i ↦
    (lt_div_iff₀ (hf_pos i)).symm
  let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ Ffn lam ≤ α_cov}
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  have hS_ne : S.Nonempty := by
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    refine ⟨max 0 (M + 1), le_max_left 0 _, ?_⟩
    have hzero : Ffn (max 0 (M + 1)) = 0 := by
      dsimp only [Ffn]
      rw [empiricalExpectation_def, Fintype.card_fin]
      have hsum0 : ∑ i : Fin m,
          (if max 0 (M + 1) * fInit (dS2 i).1 < resSq m₀ (dS2 i)
            then wHat (dS2 i).1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hle : r i ≤ M := Finset.le_sup' r (Finset.mem_univ i)
        have hnlt : ¬ max 0 (M + 1) < r i :=
          not_lt.mpr (hle.trans ((by linarith : M ≤ M + 1).trans (le_max_right 0 _)))
        have hnlt' : ¬ max 0 (M + 1) * fInit (dS2 i).1 < resSq m₀ (dS2 i) :=
          (hlt_iff _ i).not.mpr hnlt
        simp [hnlt']
      rw [hsum0, mul_zero]
    exact hzero.le.trans hα_nn
  have hlam_eq : lamStar = sInf S := alg1ShrinkageLevel_def m₀ wHat α_cov fInit dS2
  have hF_eq : F = Ffn lamStar := rfl
  have hupper : F ≤ α_cov := by
    let T_gt : Finset (Fin m) := Finset.univ.filter fun i ↦ lamStar < r i
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ T_gt, lamStar + ε < r i := by
      rcases T_gt.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (by simp [hemp] at hi)⟩
      · let m_gt : ℝ := T_gt.inf' hne r
        have hm_gt : lamStar < m_gt := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2
        refine ⟨(m_gt - lamStar) / 2, by linarith, fun i hi ↦ ?_⟩
        have hle := Finset.inf'_le r hi
        linarith
    obtain ⟨ε, hε_pos, hε_lt⟩ := hex_eps
    have hlt_sInf : sInf S < lamStar + ε := by
      rw [← hlam_eq]
      exact lt_add_of_pos_right lamStar hε_pos
    obtain ⟨lam, hlam_S, hlam_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_sInf
    have hlam_ge : lamStar ≤ lam := hlam_eq ▸ csInf_le hS_bdd hlam_S
    have hpt_eq : F = Ffn lam := by
      rw [hF_eq]
      dsimp only [Ffn]
      rw [empiricalExpectation_def, empiricalExpectation_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lamStar < r i
      · have hi_mem : i ∈ T_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hi_lam : lam < r i := hlam_lt.trans (hε_lt i hi_mem)
        have h1 : lamStar * fInit (dS2 i).1 < resSq m₀ (dS2 i) := (hlt_iff _ i).mpr hi
        have h2 : lam * fInit (dS2 i).1 < resSq m₀ (dS2 i) := (hlt_iff _ i).mpr hi_lam
        simp [h1, h2]
      · have hn_lam : ¬ lam < r i := fun h ↦ hi (hlam_ge.trans_lt h)
        have h1 : ¬ lamStar * fInit (dS2 i).1 < resSq m₀ (dS2 i) := (hlt_iff _ i).not.mpr hi
        have h2 : ¬ lam * fInit (dS2 i).1 < resSq m₀ (dS2 i) := (hlt_iff _ i).not.mpr hn_lam
        simp [h1, h2]
    exact hpt_eq.trans_le hlam_S.2
  refine ⟨hupper, ?_⟩
  rcases eq_or_lt_of_le (alg1ShrinkageLevel_nonneg m₀ wHat α_cov fInit dS2) with h0 | hpos
  · exact Or.inl h0.symm
  · refine Or.inr ?_
    let T_lt : Finset (Fin m) := Finset.univ.filter fun i ↦ r i < lamStar
    have hex_delta : ∃ δ : ℝ, 0 < δ ∧ δ ≤ lamStar ∧ ∀ i ∈ T_lt, r i < lamStar - δ := by
      rcases T_lt.eq_empty_or_nonempty with hemp | hne
      · exact ⟨lamStar / 2, by linarith, by linarith, fun i hi ↦ False.elim (by simp [hemp] at hi)⟩
      · let M_lt : ℝ := T_lt.sup' hne r
        have hM_lt : M_lt < lamStar := (Finset.sup'_lt_iff hne).mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2
        refine ⟨min (lamStar / 2) ((lamStar - M_lt) / 2), lt_min (by linarith) (by linarith),
          (min_le_left _ _).trans (by linarith), fun i hi ↦ ?_⟩
        have hle := Finset.le_sup' r hi
        have hmin := min_le_right (lamStar / 2) ((lamStar - M_lt) / 2)
        linarith
    obtain ⟨δ, hδ_pos, hδ_le, hδ_gt⟩ := hex_delta
    have hnot_S : lamStar - δ ∉ S := fun hmem ↦ by
      have hle : lamStar ≤ lamStar - δ := by
        have h1 := csInf_le hS_bdd hmem
        rwa [← hlam_eq] at h1
      linarith
    have hgt_alpha : α_cov < Ffn (lamStar - δ) := by
      by_contra hle
      exact hnot_S ⟨sub_nonneg.mpr hδ_le, not_lt.mp hle⟩
    let EqSet : Finset (Fin m) := Finset.univ.filter fun i ↦ r i = lamStar
    have hEq_card : EqSet.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact hties i j hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have hdiff_le : Ffn (lamStar - δ) - F ≤ W' / (m : ℝ) := by
      rw [hF_eq]
      dsimp only [Ffn]
      rw [empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin, ← mul_sub,
        ← Finset.sum_sub_distrib, inv_mul_le_iff₀ hm_pos, mul_div_cancel₀ _ hm_pos.ne']
      calc ∑ i : Fin m,
            ((if (lamStar - δ) * fInit (dS2 i).1 < resSq m₀ (dS2 i) then wHat (dS2 i).1 else 0) -
              if lamStar * fInit (dS2 i).1 < resSq m₀ (dS2 i) then wHat (dS2 i).1 else 0)
          ≤ ∑ _i ∈ EqSet, W' := by
            rw [← Finset.sum_subset (Finset.subset_univ EqSet)]
            · refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs <;> linarith [hw_nn (dS2 i).1, hw_le (dS2 i).1, hW'_nn]
            · intro i _ hi_not
              have hne_eq : r i ≠ lamStar := fun heq ↦
                hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
              rcases lt_or_gt_of_ne hne_eq with hlt | hgt
              · have hi_mem : i ∈ T_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
                have hn1 : ¬ (lamStar - δ) * fInit (dS2 i).1 < resSq m₀ (dS2 i) :=
                  (hlt_iff _ i).not.mpr (not_lt.mpr (hδ_gt i hi_mem).le)
                have hn2 : ¬ lamStar * fInit (dS2 i).1 < resSq m₀ (dS2 i) :=
                  (hlt_iff _ i).not.mpr (not_lt.mpr hlt.le)
                simp [hn1, hn2]
              · have hp1 : (lamStar - δ) * fInit (dS2 i).1 < resSq m₀ (dS2 i) :=
                  (hlt_iff _ i).mpr ((sub_lt_self lamStar hδ_pos).trans hgt)
                have hp2 : lamStar * fInit (dS2 i).1 < resSq m₀ (dS2 i) := (hlt_iff _ i).mpr hgt
                simp [hp1, hp2]
        _ = (EqSet.card : ℝ) * W' := by simp
        _ ≤ 1 * W' := mul_le_mul_of_nonneg_right (by exact_mod_cast hEq_card) hW'_nn
        _ = W' := one_mul W'
    linarith

/-- On a sample with positive residuals `resSq m₀ (dS2 i) > 0`, positive `fInit + δ > 0`, and no
ratio ties, `alg2ShrinkageLevel` satisfies `0 < λ*` and `α_cov ≤ G(λ*) ≤ α_cov + 1 / m` when
`α_cov < 1`. -/
theorem alg2Shrinkage_empirical_sandwich {β : Type*} {m : ℕ} (hm : 0 < m)
    {m₀ fInit : β → ℝ} {δ α_cov : ℝ} {dS2 : Fin m → β × ℝ}
    (hc_pos : ∀ i, 0 < fInit (dS2 i).1 + δ)
    (hr_pos : ∀ i, 0 < resSq m₀ (dS2 i))
    (hα_nn : 0 ≤ α_cov) (hα_lt : α_cov < 1)
    (hties : ∀ i j : Fin m, i ≠ j →
      resSq m₀ (dS2 i) / (fInit (dS2 i).1 + δ) ≠ resSq m₀ (dS2 j) / (fInit (dS2 j).1 + δ)) :
    let lamStar := alg2ShrinkageLevel m₀ δ α_cov fInit dS2
    let G := empiricalExpectation dS2
      (fun z ↦ if lamStar * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0)
    0 < lamStar ∧ α_cov ≤ G ∧ G ≤ α_cov + 1 / (m : ℝ) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  intro lamStar G
  let Gfn : ℝ → ℝ := fun lam ↦
    empiricalExpectation dS2 (fun z ↦ if lam * (fInit z.1 + δ) ≤ resSq m₀ z then (1 : ℝ) else 0)
  let r : Fin m → ℝ := fun i ↦ resSq m₀ (dS2 i) / (fInit (dS2 i).1 + δ)
  have hr_ratio_pos : ∀ i, 0 < r i := fun i ↦ div_pos (hr_pos i) (hc_pos i)
  have hle_iff : ∀ lam : ℝ, ∀ i : Fin m,
      lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) ↔ lam ≤ r i := fun lam i ↦
    (le_div_iff₀ (hc_pos i)).symm
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ Gfn lam ≤ α_cov}
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  have hS_ne : S.Nonempty := by
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    have hM_pos : 0 < M + 1 := by
      have := (hr_ratio_pos ⟨0, hm⟩).trans_le (Finset.le_sup' r (Finset.mem_univ ⟨0, hm⟩))
      linarith
    refine ⟨M + 1, hM_pos, ?_⟩
    have hzero : Gfn (M + 1) = 0 := by
      dsimp only [Gfn]
      rw [empiricalExpectation_def, Fintype.card_fin]
      have hsum0 : ∑ i : Fin m,
          (if (M + 1) * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i)
            then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hle : r i ≤ M := Finset.le_sup' r (Finset.mem_univ i)
        have hnle : ¬ (M + 1) * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
          (hle_iff _ i).not.mpr (not_le.mpr (hle.trans_lt (lt_add_one M)))
        simp [hnle]
      rw [hsum0, mul_zero]
    exact hzero.le.trans hα_nn
  have hlam_eq : lamStar = sInf S := alg2ShrinkageLevel_def m₀ δ α_cov fInit dS2
  have hG_eq : G = Gfn lamStar := rfl
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ hr_ratio_pos i
  have hlam_ge_min : r_min ≤ lamStar := by
    rw [hlam_eq]
    refine le_csInf hS_ne fun lam hlam ↦ ?_
    by_contra hlt
    push Not at hlt
    have hone : Gfn lam = 1 := by
      dsimp only [Gfn]
      rw [empiricalExpectation_def, Fintype.card_fin]
      have hsum1 : ∑ i : Fin m,
          (if lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) then (1 : ℝ) else 0) = m := by
        calc ∑ i : Fin m,
              (if lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) then (1 : ℝ) else 0)
            = ∑ _i : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
              have hle : lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
                (hle_iff _ i).mpr (hlt.le.trans (Finset.inf'_le r (Finset.mem_univ i)))
              simp [hle]
          _ = m := by simp
      rw [hsum1, inv_mul_cancel₀ hm_pos.ne']
    linarith [hlam.2]
  have hlam_pos : 0 < lamStar := hr_min_pos.trans_le hlam_ge_min
  have hlower : α_cov ≤ G := by
    let T_lt : Finset (Fin m) := Finset.univ.filter fun i ↦ r i < lamStar
    have hex_delta : ∃ η : ℝ, 0 < η ∧ η < lamStar ∧ ∀ i ∈ T_lt, r i < lamStar - η := by
      rcases T_lt.eq_empty_or_nonempty with hemp | hne
      · exact ⟨lamStar / 2, by linarith, by linarith,
          fun i hi ↦ False.elim (by simp [hemp] at hi)⟩
      · let M_lt : ℝ := T_lt.sup' hne r
        have hM_lt : M_lt < lamStar := (Finset.sup'_lt_iff hne).mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2
        refine ⟨min (lamStar / 2) ((lamStar - M_lt) / 2), lt_min (by linarith) (by linarith),
          (min_le_left _ _).trans_lt (by linarith), fun i hi ↦ ?_⟩
        have hle := Finset.le_sup' r hi
        have hmin := min_le_right (lamStar / 2) ((lamStar - M_lt) / 2)
        linarith
    obtain ⟨η, hη_pos, hη_lt, hη_gt⟩ := hex_delta
    have hnot_S : lamStar - η ∉ S := fun hmem ↦ by
      have hle : lamStar ≤ lamStar - η := by
        have h1 := csInf_le hS_bdd hmem
        rwa [← hlam_eq] at h1
      linarith
    have hgt_alpha : α_cov < Gfn (lamStar - η) := by
      by_contra hle
      exact hnot_S ⟨sub_pos.mpr hη_lt, not_lt.mp hle⟩
    have heq_G : Gfn (lamStar - η) = G := by
      rw [hG_eq]
      dsimp only [Gfn]
      rw [empiricalExpectation_def, empiricalExpectation_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lamStar ≤ r i
      · have hi1 : (lamStar - η) * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
          (hle_iff _ i).mpr ((sub_le_self lamStar hη_pos.le).trans hi)
        have hi2 : lamStar * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) := (hle_iff _ i).mpr hi
        simp [hi1, hi2]
      · have hlt : r i < lamStar := not_le.mp hi
        have hi_mem : i ∈ T_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hn1 : ¬ (lamStar - η) * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
          (hle_iff _ i).not.mpr (not_le.mpr (hη_gt i hi_mem))
        have hn2 : ¬ lamStar * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
          (hle_iff _ i).not.mpr hi
        simp [hn1, hn2]
    exact (heq_G ▸ hgt_alpha).le
  have hupper : G ≤ α_cov + 1 / (m : ℝ) := by
    let T_gt : Finset (Fin m) := Finset.univ.filter fun i ↦ lamStar < r i
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ T_gt, lamStar + ε ≤ r i := by
      rcases T_gt.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (by simp [hemp] at hi)⟩
      · let m_gt : ℝ := T_gt.inf' hne r
        have hm_gt : lamStar < m_gt := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
          (Finset.mem_filter.mp hi).2
        refine ⟨(m_gt - lamStar) / 2, by linarith, fun i hi ↦ ?_⟩
        have hle := Finset.inf'_le r hi
        linarith
    obtain ⟨ε, hε_pos, hε_le⟩ := hex_eps
    have hlt_sInf : sInf S < lamStar + ε := by
      rw [← hlam_eq]
      exact lt_add_of_pos_right lamStar hε_pos
    obtain ⟨lam, hlam_S, hlam_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_sInf
    have hlam_ge : lamStar ≤ lam := hlam_eq ▸ csInf_le hS_bdd hlam_S
    let EqSet : Finset (Fin m) := Finset.univ.filter fun i ↦ r i = lamStar
    have hEq_card : EqSet.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact hties i j hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have hdiff_le : G - Gfn lam ≤ 1 / (m : ℝ) := by
      rw [hG_eq]
      dsimp only [Gfn]
      rw [empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin, ← mul_sub,
        ← Finset.sum_sub_distrib, inv_mul_le_iff₀ hm_pos, mul_one_div_cancel hm_pos.ne']
      calc ∑ i : Fin m,
            ((if lamStar * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) then (1 : ℝ) else 0) -
              if lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ EqSet, (1 : ℝ) := by
            rw [← Finset.sum_subset (Finset.subset_univ EqSet)]
            · refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs <;> norm_num
            · intro i _ hi_not
              have hne_eq : r i ≠ lamStar := fun heq ↦
                hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
              rcases lt_or_gt_of_ne hne_eq with hlt | hgt
              · have hn1 : ¬ lamStar * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
                  (hle_iff _ i).not.mpr (not_le.mpr hlt)
                have hn2 : ¬ lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
                  (hle_iff _ i).not.mpr (not_le.mpr (hlt.trans_le hlam_ge))
                simp [hn1, hn2]
              · have hi_mem : i ∈ T_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
                have hp1 : lamStar * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
                  (hle_iff _ i).mpr hgt.le
                have hp2 : lam * (fInit (dS2 i).1 + δ) ≤ resSq m₀ (dS2 i) :=
                  (hle_iff _ i).mpr (hlam_lt.le.trans (hε_le i hi_mem))
                simp [hp1, hp2]
        _ = (EqSet.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hEq_card
    linarith [hlam_S.2]
  exact ⟨hlam_pos, hlower, hupper⟩

end ShrinkageSandwiches

/-! ### 4. Multiplicative Binomial Chernoff Bounds for i.i.d. Empirical Indicators -/

section BinomialChernoff

/-- Universal upper multiplicative Chernoff bound for the empirical frequency of a measurable
event `E` of probability `p = P.real E` over `m` i.i.d. draws when `p < α_cov`:
`(P^m).real {α_cov ≤ empFreq E} ≤ exp (-m * (α_cov - p)^2 / (2 * p + 2 * (α_cov - p) / 3))`. -/
theorem binomial_ge_alpha_le_exp_universal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {E : Set Ω} (hE : MeasurableSet E) {α_cov : ℝ} (hα : P.real E < α_cov) :
    let p := P.real E
    (Measure.pi fun _ : Fin m ↦ P).real
        {d : Fin m → Ω | α_cov ≤ empiricalExpectation d (E.indicator fun _ ↦ (1 : ℝ))} ≤
      Real.exp (-(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3)) := by
  intro p
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_nn : 0 ≤ p := measureReal_nonneg
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · have hα_pos : 0 < α_cov := hp0 ▸ hα
    have hP_null : P E = 0 := by
      have hp_sym : P.real E = 0 := hp0.symm
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hp_sym
      exact hp_sym.resolve_right (measure_ne_top P E)
    have hae_not_P : ∀ᵐ ω ∂P, ω ∉ E := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hP_null
    have hae_not : ∀ᵐ d ∂Pm, ∀ i : Fin m, d i ∉ E := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq.symm ▸ hae_not_P)
    have hPm_null : Pm {d : Fin m → Ω |
        α_cov ≤ empiricalExpectation d (E.indicator fun _ ↦ (1 : ℝ))} = 0 := by
      refine measure_mono_null (fun d hd ↦ ?_) (ae_iff.mp hae_not)
      by_contra hforall
      simp only [Set.mem_ofPred_eq, not_not] at hforall
      have hemp0 : empiricalExpectation d (E.indicator fun _ ↦ (1 : ℝ)) = 0 := by
        rw [empiricalExpectation_def]
        have hsum0 : ∑ i : Fin m, E.indicator (fun _ ↦ (1 : ℝ)) (d i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hforall i) _
        rw [hsum0, mul_zero]
      rw [Set.mem_ofPred_eq, hemp0] at hd
      linarith
    rw [measureReal_def, hPm_null, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · let φ : Ω → ℝ := E.indicator fun _ ↦ (1 : ℝ)
    have hφ_meas : Measurable φ := measurable_const.indicator hE
    let X : Fin m → (Fin m → Ω) → ℝ := fun i d ↦ φ (d i)
    have hindep : iIndepFun X Pm :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ P) (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ φ)
        fun _ ↦ hφ_meas
    have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (X i) Pm := fun i _ ↦
      (hφ_meas.comp (measurable_pi_apply i)).aemeasurable
    have hX_01 : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ d ∂Pm, X i d ∈ Icc (0 : ℝ) 1 :=
      fun i _ ↦ ae_of_all Pm fun d ↦ by
        dsimp [X, φ]
        by_cases hd : d i ∈ E <;> simp [hd]
    have hX_int : ∀ i : Fin m, Pm[X i] = p := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
      rw [← integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable, hmp]
      exact integral_indicator_one hE
    have hsum_int : ∑ i ∈ (Finset.univ : Finset (Fin m)), Pm[X i] = (m : ℝ) * p := by
      simp [hX_int]
    let δ : ℝ := (α_cov - p) / p
    have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hα.le) hp_pos.le
    have hcher := hindep.measureReal_sum_ge_one_add_mul_le_exp hX_meas hX_01 hδ_nn
    have hset : {d : Fin m → Ω | α_cov ≤ empiricalExpectation d φ} ⊆
        {d : Fin m → Ω | (1 + δ) * (∑ i ∈ Finset.univ, Pm[X i]) ≤ ∑ i ∈ Finset.univ, X i d} :=
      fun d hd ↦ by
        rw [Set.mem_ofPred_eq, empiricalExpectation_def, Fintype.card_fin,
          le_inv_mul_iff₀ hm_pos] at hd
        rw [Set.mem_ofPred_eq, hsum_int]
        have hlhs : (1 + δ) * ((m : ℝ) * p) = (m : ℝ) * α_cov := by
          dsimp [δ]
          field_simp [hp_pos.ne']
          ring
        exact hlhs.trans_le hd
    have hexp_eq : -(∑ i ∈ Finset.univ, Pm[X i]) * δ ^ 2 / (2 + 2 * δ / 3) =
        -(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) := by
      rw [hsum_int]
      dsimp [δ]
      have hden1 : 2 + 2 * ((α_cov - p) / p) / 3 ≠ 0 := by positivity
      have hden2 : 2 * p + 2 * (α_cov - p) / 3 ≠ 0 := by positivity
      field_simp [hp_pos.ne', hden1, hden2]
    exact (measureReal_mono hset).trans (hcher.trans_eq (congrArg Real.exp hexp_eq))

/-- Moderate-deviation `exp (-(m : ℝ) * (α_cov - p)^2 / (3 * p))` multiplicative Chernoff bound
in the regime `p < α_cov ≤ 2 * p` (matching `exp (-(α_cov - p)^2 * n_S / (6 * p))` when
`n_S = 2 * m`). -/
theorem binomial_ge_alpha_le_exp_div_three_of_le_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {E : Set Ω} (hE : MeasurableSet E) {α_cov : ℝ}
    (hα_gt : P.real E < α_cov) (hα_le : α_cov ≤ 2 * P.real E) :
    let p := P.real E
    (Measure.pi fun _ : Fin m ↦ P).real
        {d : Fin m → Ω | α_cov ≤ empiricalExpectation d (E.indicator fun _ ↦ (1 : ℝ))} ≤
      Real.exp (-(m : ℝ) * (α_cov - p) ^ 2 / (3 * p)) := by
  intro p
  have hp_pos : 0 < p := by linarith
  have h1 := binomial_ge_alpha_le_exp_universal hm hE hα_gt
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hden_le : 2 * p + 2 * (α_cov - p) / 3 ≤ 3 * p := by linarith
  have hden_pos : 0 < 2 * p + 2 * (α_cov - p) / 3 := by
    have : 0 < α_cov - p := sub_pos.mpr hα_gt
    positivity
  rw [show -(m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3) =
      -((m : ℝ) * (α_cov - p) ^ 2 / (2 * p + 2 * (α_cov - p) / 3)) by ring,
    show -(m : ℝ) * (α_cov - p) ^ 2 / (3 * p) =
      -((m : ℝ) * (α_cov - p) ^ 2 / (3 * p)) by ring]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)

end BinomialChernoff

end

end Papers.arxiv_2405_10302

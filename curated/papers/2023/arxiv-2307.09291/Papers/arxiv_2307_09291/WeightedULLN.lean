module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2307_09291.AlgorithmWCS

import Mathlib.Probability.StrongLaw

/-!
# Weighted Uniform Strong Law and Uniform P-Value Convergence

Asymptotic concentration and population limit theory for weighted conformal p-values from Jin
and Candès (`arXiv:2307.09291v1`), under standard Lean axioms: covariate-shift integrability and
weighted SLLN, weighted ULLN (`\label{lem:ulln}`, Appendix D Lemma D.1), population limit
`limitWeightedPValCDF` (`\eqref{eq:def_F}`) and probability integral transform uniformity, and
uniform p-value convergence (`\label{lem:pval_conv}`, Lemmas B.1 & C.3).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Covariate shift integrability and pointwise strong law -/

section IntegrabilityAndSLLN

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Under `IsCovariateShift P Q w`, `z ↦ w z.1` is `P`-integrable. -/
theorem IsCovariateShift.integrable_weight {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) : Integrable (fun z ↦ w z.1) P := by
  have := h.isProbabilityMeasure_right
  have h_lint := h.lintegral_eq (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h_lint
  refine ⟨(h.measurable_weight.comp measurable_fst).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (∫⁻ z, ‖w z.1‖ₑ ∂P) = ∫⁻ z, ENNReal.ofReal (w z.1) ∂P :=
    lintegral_congr fun z ↦ Real.eNorm_of_nonneg (h.weight_nonneg z.1)
  rw [h_eq, ← h_lint]
  exact ENNReal.one_lt_top

/-- Under `IsCovariateShift P Q w`, `s.indicator (fun z ↦ w z.1)` is `P`-integrable. -/
theorem IsCovariateShift.integrable_weight_mul_indicator {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {s : Set (𝒳 × 𝒴)} (hs : MeasurableSet s) :
    Integrable (s.indicator fun z ↦ w z.1) P := h.integrable_weight.indicator hs

/-- Under `IsCovariateShift P Q w`, `∫ z, s.indicator (fun z ↦ w z.1) z ∂P = Q.real s`. -/
theorem IsCovariateShift.integral_weight_mul_indicator_eq {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {s : Set (𝒳 × 𝒴)} (hs : MeasurableSet s) :
    ∫ z, s.indicator (fun z ↦ w z.1) z ∂P = Q.real s := by
  classical
  rw [show (s.indicator fun z : 𝒳 × 𝒴 ↦ w z.1) = fun z ↦ w z.1 * s.indicator 1 z by
      ext z; by_cases hz : z ∈ s <;> simp [hz],
    ← h.integral_eq _, integral_indicator_one hs]

private theorem tendsto_weightedEmpiricalSum_ae {μ : Measure Ω}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {Z : ℕ → Ω → 𝒳 × 𝒴}
    (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, μ.map (Z i) = P)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ) {B : Set (𝒳 × 𝒴)}
    (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), B.indicator (fun z ↦ w z.1) (Z i ω)) atTop (𝓝 (Q.real B)) := by
  let g : 𝒳 × 𝒴 → ℝ := B.indicator fun z ↦ w z.1
  have hg : Measurable g := (h.measurable_weight.comp measurable_fst).indicator hB
  have hsl := strong_law_ae (fun i ↦ g ∘ Z i)
    (((hmap 0).symm ▸ h.integrable_weight_mul_indicator hB).comp_measurable (hZ 0))
    (fun _ _ hij ↦ (hindep hij).comp hg hg) fun i ↦ ⟨(hg.comp (hZ i)).aemeasurable,
      (hg.comp (hZ 0)).aemeasurable,
      by rw [← Measure.map_map hg (hZ i), ← Measure.map_map hg (hZ 0), hmap i, hmap 0]⟩
  rw [show μ[g ∘ Z 0] = Q.real B by
    change ∫ ω, g (Z 0 ω) ∂μ = Q.real B; rw [← integral_map (hZ 0).aemeasurable
      hg.aestronglyMeasurable, hmap 0, h.integral_weight_mul_indicator_eq hB]] at hsl
  exact hsl.mono fun ω hω ↦ (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [g]

/-- Almost-sure convergence of `((n + 1)⁻¹ ∑_{i=0}^n w(X_i))` to `1` under covariate shift. -/
theorem tendsto_avg_weight_ae {μ : Measure Ω}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {Z : ℕ → Ω → 𝒳 × 𝒴}
    (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, μ.map (Z i) = P)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), w (Z i ω).1) atTop (𝓝 1) := by
  have := h.isProbabilityMeasure_right
  simpa only [indicator_univ, probReal_univ] using
    tendsto_weightedEmpiricalSum_ae h hZ hmap hindep MeasurableSet.univ

end IntegrabilityAndSLLN

/-! ### Section 2: Weighted uniform strong law (Appendix D, Lemma D.1) -/

section WeightedULLN

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

private noncomputable def weightedEmpiricalMeasure (w_nat v_nat : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), w_nat i))⁻¹ •
    ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (w_nat i) • Measure.dirac (v_nat i)

private lemma weightedEmpiricalMeasure_real_eq {n : ℕ} (w_nat v_nat : ℕ → ℝ)
    (hw : ∀ i, 0 < w_nat i) {s : Set ℝ} (hs : MeasurableSet s) :
    (weightedEmpiricalMeasure w_nat v_nat n).real s =
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), s.indicator (fun _ ↦ w_nat i) (v_nat i)) /
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), w_nat i) := by
  classical
  have hW := Finset.sum_pos (fun i _ ↦ hw i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  rw [weightedEmpiricalMeasure, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hW.le, inv_mul_eq_div, ← div_mul_div_comm,
    div_self (inv_ne_zero (by positivity)), one_mul]
  congr 1; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, indicator_apply, Pi.one_apply]
  rw [ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [ENNReal.toReal_ofReal (hw i).le]

private theorem isProbabilityMeasure_weightedEmpiricalMeasure {n : ℕ} (w_nat v_nat : ℕ → ℝ)
    (hw : ∀ i, 0 < w_nat i) : IsProbabilityMeasure (weightedEmpiricalMeasure w_nat v_nat n) := ⟨by
  have hW := Finset.sum_pos (fun i _ ↦ hw i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  simp only [weightedEmpiricalMeasure, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw i).le]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hW)) ENNReal.ofReal_ne_top⟩

private lemma bddAbove_emp_Q {ι : Type*} (s : Finset ι) (Q : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure Q] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ)
    (P : ι → ℝ → Prop) [∀ i t, Decidable (P i t)] (A : ℝ → Set (𝒳 × 𝒴)) :
    BddAbove (range fun t : ℝ ↦
      |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ s, if P i t then w i else 0) - Q.real (A t)|) := by
  refine ⟨((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ s, w i) + 1, ?_⟩; rintro _ ⟨t, rfl⟩
  have h0 : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ s, if P i t then w i else 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw i, le_rfl])
  have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ s, if P i t then w i else 0) ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ s, w i := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, hw i]) (by positivity)
  exact abs_le.mpr ⟨by linarith [measureReal_le_one (μ := Q) (s := A t)],
    by linarith [measureReal_nonneg (μ := Q) (s := A t)]⟩

private lemma tendsto_div_of_tendsto_one {a W : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hW : Tendsto W atTop (𝓝 1)) : Tendsto (fun n ↦ |a n / W n - L|) atTop (𝓝 0) := by
  have hdiv := ha.div hW one_ne_zero; rw [div_one] at hdiv; simpa using (hdiv.sub_const L).abs

private lemma tendsto_sSup_of_nonneg_of_le {D : ℕ → Set ℝ} {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hne : ∀ n, ∃ d ∈ D n, 0 ≤ d) (hle : ∀ n d, d ∈ D n → d ≤ B n) :
    Tendsto (fun n ↦ sSup (D n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun n ↦ let ⟨_, hd, h0⟩ := hne n; h0.trans (le_csSup ⟨B n, hle n⟩ hd))
    (fun n ↦ let ⟨_, hd, _⟩ := hne n; csSup_le ⟨_, hd⟩ (hle n))

section WeightedULLNTheorems

variable {μ : Measure Ω} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
  (h : IsCovariateShift P Q w) {Z : ℕ → Ω → 𝒳 × 𝒴} (hZ : ∀ i, Measurable (Z i))
  (hmap : ∀ i, μ.map (Z i) = P) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
include h hZ hmap hindep

/-- **Appendix D Lemma D.1**: weighted uniform strong law of large numbers
for `f (Z i ω) ≤ t` over `t ∈ ℝ` under covariate shift `IsCovariateShift P Q w`. -/
theorem tendsto_sSup_weightedEmpiricalCDF_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1),
          if f (Z i ω) ≤ t then w (Z i ω).1 else 0) - Q.real {z | f z ≤ t}|)) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right; let ν : Measure ℝ := Q.map f
  have hν : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hf .univ]; simp⟩
  have hae (s : ℕ → ℕ → Set ℝ) (hs : ∀ m k, MeasurableSet (s m k)) : ∀ᵐ ω ∂μ, ∀ m k,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        (s m k).indicator (fun _ ↦ w (Z i ω).1) (f (Z i ω))) atTop (𝓝 (ν.real (s m k))) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ (map_measureReal_apply hf (hs m k)) ▸
      tendsto_weightedEmpiricalSum_ae h hZ hmap hindep (hf (hs m k))
  filter_upwards [tendsto_avg_weight_ae h hZ hmap hindep, hae (fun m k ↦ Iic (ν.quantile
      ((k : ℝ) / m))) (fun _ _ ↦ measurableSet_Iic), hae (fun m k ↦ Iio (ν.quantile
      ((k : ℝ) / m))) (fun _ _ ↦ measurableSet_Iio)] with ω hω_W hω_Iic hω_Iio
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε); let m := max 2 r; have hm2 : 2 ≤ m := le_max_left 2 r
  have h1m : 1 / (m : ℝ) < ε / 2 := (one_div_lt (by positivity) (half_pos hε)).mpr
    (by rw [one_div_div]; exact hr.trans_le (by exact_mod_cast le_max_right 2 r))
  let P_emp := weightedEmpiricalMeasure (fun i ↦ w (Z i ω).1) (fun i ↦ f (Z i ω))
  let W_avg (n : ℕ) := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), w (Z i ω).1
  have hlim {s : Set ℝ} (hs : MeasurableSet s) (hωs : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n + 1), s.indicator (fun _ ↦ w (Z i ω).1) (f (Z i ω)))
      atTop (𝓝 (ν.real s))) : ∀ᶠ n : ℕ in atTop, |(P_emp n).real s - ν.real s| < ε / 4 := by
    simpa only [P_emp, weightedEmpiricalMeasure_real_eq _ _ (fun _ ↦ h.weight_pos _) hs] using
      (tendsto_div_of_tendsto_one hωs hω_W).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  have hall := (eventually_all_finset (Finset.Ico 1 m)).mpr fun k _ ↦
    ((hlim measurableSet_Iic (hω_Iic m k)).and (hlim measurableSet_Iio (hω_Iio m k))).mono
      fun _ hn ↦ max_lt hn.1 hn.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((by simpa [W_avg] using (hω_W.sub_const 1).abs :
      Tendsto (fun n ↦ |W_avg n - 1|) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : 0 < ε / 4))).and hall)
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hWn, halln⟩ := hN n hn
  have hP_emp : IsProbabilityMeasure (P_emp n) :=
    isProbabilityMeasure_weightedEmpiricalMeasure _ _ (fun _ ↦ h.weight_pos _)
  have h_pt (t : ℝ) : |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1),
        if f (Z i ω) ≤ t then w (Z i ω).1 else 0) - Q.real {z | f z ≤ t}| ≤
      |W_avg n - 1| + kolmogorovSmirnovDist (P_emp n) ν := by
    rw [show ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), if f (Z i ω) ≤ t then w (Z i ω).1
          else 0) = W_avg n * cdf (P_emp n) t by
        simp only [P_emp, W_avg, cdf_eq_real,
          weightedEmpiricalMeasure_real_eq _ _ (fun _ ↦ h.weight_pos _) measurableSet_Iic,
          indicator_apply, mem_Iic]
        field_simp [(Finset.sum_pos (fun _ _ ↦ h.weight_pos _)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩).ne'],
      show Q.real {z | f z ≤ t} = cdf ν t by
        rw [cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]; rfl,
      show W_avg n * cdf (P_emp n) t - cdf ν t =
        (W_avg n - 1) * cdf (P_emp n) t + (cdf (P_emp n) t - cdf ν t) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_cdf_sub_le_kolmogorovSmirnovDist _ ν t))
    simpa [abs_mul, abs_of_nonneg (cdf_nonneg _ t)] using
      mul_le_mul_of_nonneg_left (cdf_le_one (P_emp n) t) (abs_nonneg (W_avg n - 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
    (le_csSup (bddAbove_emp_Q _ Q _ (fun _ ↦ h.weight_nonneg _) n _ _) ⟨0, rfl⟩))]
  linarith [csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h_pt t),
    kolmogorovSmirnovDist_le_inv_add_sup_quantile (P_emp n) ν hm2,
    (Finset.sup'_lt_iff (H := Finset.nonempty_Ico.mpr (lt_of_lt_of_le one_lt_two hm2))).mpr halln]

/-- Strict-inequality variant of Lemma D.1 for `f (Z i ω) < t`. -/
theorem tendsto_sSup_weightedEmpiricalCDF_lt_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1),
          if f (Z i ω) < t then w (Z i ω).1 else 0) - Q.real {z | f z < t}|)) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right
  filter_upwards [tendsto_sSup_weightedEmpiricalCDF_ae h hZ hmap hindep hf.neg,
    tendsto_avg_weight_ae h hZ hmap hindep] with ω hω_neg hω_W
  simp only [Pi.neg_apply] at hω_neg
  refine tendsto_sSup_of_nonneg_of_le
    (by simpa only [sub_self, abs_zero, add_zero] using (hω_W.sub_const 1).abs.add hω_neg)
    (fun n ↦ ⟨_, ⟨0, rfl⟩, abs_nonneg _⟩) ?_
  rintro n _ ⟨t, rfl⟩; dsimp only
  have hsum : (∑ i ∈ Finset.range (n + 1), if f (Z i ω) < t then w (Z i ω).1 else 0) =
      (∑ i ∈ Finset.range (n + 1), w (Z i ω).1) -
        ∑ i ∈ Finset.range (n + 1), if -f (Z i ω) ≤ -t then w (Z i ω).1 else 0 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> linarith
  have hQ : Q.real {z | f z < t} = 1 - Q.real {z | -f z ≤ -t} := by
    rw [show {z : 𝒳 × 𝒴 | f z < t} = ((-f) ⁻¹' Iic (-t))ᶜ by ext z; simp [not_le],
      probReal_compl_eq_one_sub (hf.neg measurableSet_Iic)]; rfl
  rw [hsum, hQ, mul_sub, sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add le_rfl
    (le_csSup (bddAbove_emp_Q _ Q _ (fun _ ↦ h.weight_nonneg _) n _ _) ⟨-t, rfl⟩))

/-- Singleton-level variant of Lemma D.1 for `f (Z i ω) = t`. -/
theorem tendsto_sSup_weightedEmpiricalMass_eq_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1),
          if f (Z i ω) = t then w (Z i ω).1 else 0) - Q.real {z | f z = t}|)) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right
  filter_upwards [tendsto_sSup_weightedEmpiricalCDF_ae h hZ hmap hindep hf,
    tendsto_sSup_weightedEmpiricalCDF_lt_ae h hZ hmap hindep hf] with ω hω_le hω_lt
  refine tendsto_sSup_of_nonneg_of_le (by simpa only [add_zero] using hω_le.add hω_lt)
    (fun n ↦ ⟨_, ⟨0, rfl⟩, abs_nonneg _⟩) ?_
  rintro n _ ⟨t, rfl⟩; dsimp only
  have hsum : (∑ i ∈ Finset.range (n + 1), if f (Z i ω) = t then w (Z i ω).1 else 0) =
      (∑ i ∈ Finset.range (n + 1), if f (Z i ω) ≤ t then w (Z i ω).1 else 0) -
        ∑ i ∈ Finset.range (n + 1), if f (Z i ω) < t then w (Z i ω).1 else 0 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hlt : f (Z i ω) < t <;> [simp [hlt, hlt.le, hlt.ne];
        (by_cases heq : f (Z i ω) = t <;> simp [hlt, heq, le_iff_lt_or_eq])]
  have hQ : Q.real {z | f z = t} = Q.real {z | f z ≤ t} - Q.real {z | f z < t} := by
    have hm_eq : MeasurableSet {z : 𝒳 × 𝒴 | f z = t} := hf (measurableSet_singleton t)
    have hunion : {z : 𝒳 × 𝒴 | f z ≤ t} = {z | f z < t} ∪ {z | f z = t} := by
      ext z; simp [le_iff_lt_or_eq]
    rw [hunion, measureReal_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.ne h2) hm_eq]
    ring
  rw [hsum, hQ, mul_sub, sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add
    (le_csSup (bddAbove_emp_Q _ Q _ (fun _ ↦ h.weight_nonneg _) n _ _) ⟨t, rfl⟩)
    (le_csSup (bddAbove_emp_Q _ Q _ (fun _ ↦ h.weight_nonneg _) n _ _) ⟨t, rfl⟩))

/-- `Fin (n + 1)`-indexed formulation of Lemma D.1 (`≤`). -/
theorem tendsto_sSup_weightedEmpiricalCDF_fin_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦ |((n + 1 : ℕ) : ℝ)⁻¹ *
      (∑ i : Fin (n + 1), if f (Z i ω) ≤ t then w (Z i ω).1 else 0) - Q.real {z | f z ≤ t}|))
      atTop (𝓝 0) :=
  (tendsto_sSup_weightedEmpiricalCDF_ae h hZ hmap hindep hf).mono fun ω hω ↦ hω.congr fun n ↦
    congrArg (sSup ∘ range) <| funext fun t ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if f (Z i ω) ≤ t then w (Z i ω).1 else 0) (n + 1)]

/-- `Fin (n + 1)`-indexed formulation of Lemma D.1 (`<`). -/
theorem tendsto_sSup_weightedEmpiricalCDF_lt_fin_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦ |((n + 1 : ℕ) : ℝ)⁻¹ *
      (∑ i : Fin (n + 1), if f (Z i ω) < t then w (Z i ω).1 else 0) - Q.real {z | f z < t}|))
      atTop (𝓝 0) :=
  (tendsto_sSup_weightedEmpiricalCDF_lt_ae h hZ hmap hindep hf).mono fun ω hω ↦ hω.congr fun n ↦
    congrArg (sSup ∘ range) <| funext fun t ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if f (Z i ω) < t then w (Z i ω).1 else 0) (n + 1)]

/-- `Fin (n + 1)`-indexed formulation of Lemma D.1 (`=`). -/
theorem tendsto_sSup_weightedEmpiricalMass_eq_fin_ae {f : 𝒳 × 𝒴 → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦ |((n + 1 : ℕ) : ℝ)⁻¹ *
      (∑ i : Fin (n + 1), if f (Z i ω) = t then w (Z i ω).1 else 0) - Q.real {z | f z = t}|))
      atTop (𝓝 0) :=
  (tendsto_sSup_weightedEmpiricalMass_eq_ae h hZ hmap hindep hf).mono fun ω hω ↦ hω.congr fun n ↦
    congrArg (sSup ∘ range) <| funext fun t ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if f (Z i ω) = t then w (Z i ω).1 else 0) (n + 1)]

end WeightedULLNTheorems

end WeightedULLN

/-! ### Section 3: Population limit function and probability integral transform -/

section PopulationLimit

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Population randomized weighted conformal p-value limit function (`\eqref{eq:def_F}`,
`appendix.tex:118`): `F(v, u) = Q(V(X, Y) < v) + u * Q(V(X, Y) = v)`. -/
noncomputable def limitWeightedPValCDF (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (v u : ℝ) : ℝ :=
  Q.real {z | V z.1 z.2 < v} + u * Q.real {z | V z.1 z.2 = v}

theorem limitWeightedPValCDF_def (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (v u : ℝ) :
    limitWeightedPValCDF Q V v u =
      Q.real {z | V z.1 z.2 < v} + u * Q.real {z | V z.1 z.2 = v} := rfl

@[simp] theorem limitWeightedPValCDF_zero (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (v : ℝ) :
    limitWeightedPValCDF Q V v 0 = Q.real {z | V z.1 z.2 < v} := by simp [limitWeightedPValCDF_def]

theorem limitWeightedPValCDF_one (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) (v : ℝ) :
    limitWeightedPValCDF Q V v 1 = Q.real {z | V z.1 z.2 ≤ v} := by
  have hm : MeasurableSet {z : 𝒳 × 𝒴 | V z.1 z.2 = v} := hV (measurableSet_singleton v)
  rw [limitWeightedPValCDF_def, one_mul, ← measureReal_union
    (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.ne h2) hm]; congr 1; ext z; simp [le_iff_lt_or_eq]

theorem limitWeightedPValCDF_nonneg (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (v : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ limitWeightedPValCDF Q V v u :=
  add_nonneg measureReal_nonneg (mul_nonneg hu measureReal_nonneg)

theorem limitWeightedPValCDF_mono_u (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (v : ℝ) :
    Monotone (limitWeightedPValCDF Q V v) := fun _ _ _ ↦ by
  simp only [limitWeightedPValCDF_def]; gcongr

theorem limitWeightedPValCDF_le_one (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) (v : ℝ) {u : ℝ} (hu : u ≤ 1) :
    limitWeightedPValCDF Q V v u ≤ 1 :=
  (limitWeightedPValCDF_mono_u Q V v hu).trans
    ((limitWeightedPValCDF_one Q V hV v).symm ▸ measureReal_le_one)

theorem limitWeightedPValCDF_le_of_lt (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) {v₁ v₂ : ℝ} (hv : v₁ < v₂)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ≤ 1) (hu₂ : 0 ≤ u₂) :
    limitWeightedPValCDF Q V v₁ u₁ ≤ limitWeightedPValCDF Q V v₂ u₂ :=
  ((limitWeightedPValCDF_mono_u Q V v₁ hu₁).trans_eq (limitWeightedPValCDF_one Q V hV v₁)).trans
    ((measureReal_mono (s₁ := {z | V z.1 z.2 ≤ v₁}) fun _ hz ↦ lt_of_le_of_lt
        (Set.mem_ofPred_eq.mp hz) hv).trans ((limitWeightedPValCDF_zero Q V v₂).symm.trans_le
      (limitWeightedPValCDF_mono_u Q V v₂ hu₂)))

theorem limitWeightedPValCDF_mono_v (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun v ↦ limitWeightedPValCDF Q V v u) := fun _ _ hv ↦
  hv.eq_or_lt.elim (fun h' ↦ h' ▸ le_rfl) (limitWeightedPValCDF_le_of_lt Q V hV · hu.2 hu.1)

private lemma measureReal_Iio_add_singleton (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    ν.real (Iio x) + ν.real {x} = ν.real (Iic x) := by
  rw [← measureReal_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.ne h2)
    (measurableSet_singleton x), Iio_union_right]

private lemma measurable_realPIT (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable fun p : ℝ × ℝ ↦ ν.real (Iio p.1) + p.2 * ν.real {p.1} := by
  have h1 : Monotone fun x ↦ ν.real (Iio x) := fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)
  have h2 : Monotone fun x ↦ ν.real (Iic x) := fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
  simp_rw [fun x ↦ eq_sub_of_add_eq' (measureReal_Iio_add_singleton ν x)]
  exact (h1.measurable.comp measurable_fst).add
    (measurable_snd.mul ((h2.measurable.comp measurable_fst).sub
      (h1.measurable.comp measurable_fst)))

private lemma limitWeightedPValCDF_eq_map_real (Q : Measure (𝒳 × 𝒴)) (V : 𝒳 → 𝒴 → ℝ)
    (hV : Measurable (Function.uncurry V)) (v u : ℝ) :
    limitWeightedPValCDF Q V v u =
      (Q.map (Function.uncurry V)).real (Iio v) + u * (Q.map (Function.uncurry V)).real {v} := by
  rw [limitWeightedPValCDF_def, map_measureReal_apply hV measurableSet_Iio,
    map_measureReal_apply hV (measurableSet_singleton v)]; rfl

theorem measurable_limitWeightedPValCDF (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : ℝ × ℝ ↦ limitWeightedPValCDF Q V p.1 p.2 :=
  have : IsFiniteMeasure (Q.map (Function.uncurry V)) :=
    ⟨by rw [Measure.map_apply hV .univ, preimage_univ]; exact measure_lt_top Q _⟩
  by simpa only [limitWeightedPValCDF_eq_map_real Q V hV] using measurable_realPIT _

theorem limitWeightedPValCDF_eq_cdf_of_nullSingleton (Q : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure Q] (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))] (v u : ℝ) :
    limitWeightedPValCDF Q V v u = cdf (Q.map (Function.uncurry V)) v := by
  have : IsProbabilityMeasure (Q.map (Function.uncurry V)) :=
    ⟨by rw [Measure.map_apply hV .univ]; simp⟩
  rw [limitWeightedPValCDF_eq_map_real Q V hV, show (Q.map (Function.uncurry V)).real {v} = 0 by
    simp [measureReal_def], mul_zero, add_zero,
    measureReal_congr (Iio_ae_eq_Iic (μ := Q.map (Function.uncurry V))), ← cdf_eq_real]

private lemma restrict_Icc_realPIT_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] {x t : ℝ}
    (hIio : t ≤ ν.real (Iio x)) (hcdf : t < cdf ν x) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u | ν.real (Iio x) + u * ν.real {x} ≤ t} = 0 := by
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null (fun u ⟨huE, hu0, _⟩ ↦ mem_singleton_iff.mpr ?_) (measure_singleton 0)
  rw [cdf_eq_real, ← measureReal_Iio_add_singleton ν x] at hcdf
  change ν.real (Iio x) + u * ν.real {x} ≤ t at huE
  exact le_antisymm (by by_contra h; nlinarith [measureReal_nonneg (μ := ν) (s := {x})]) hu0

private lemma measureReal_realPIT_le_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ν.prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : ℝ × ℝ | ν.real (Iio p.1) + p.2 * ν.real {p.1} ≤ t} = t := by
  let μ_u : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have h_u_prob : IsProbabilityMeasure μ_u := ⟨by simp [μ_u]⟩
  let E : Set (ℝ × ℝ) := {p | ν.real (Iio p.1) + p.2 * ν.real {p.1} ≤ t}
  have hE_meas : MeasurableSet E := measurableSet_le (measurable_realPIT ν) measurable_const
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hae : ∀ᵐ x ∂ν, 0 < cdf ν x := ((eventually_countable_forall (l := ae ν) (ι := ℚ)
        (α := ℝ)).2 fun q ↦ ν.ae_not_of_lt_of_cdf_eq q).mono fun x hx ↦ lt_of_le_of_ne
      (cdf_nonneg ν x) (Ne.symm fun h0 ↦ (exists_rat_btwn (sub_one_lt x)).elim fun q ⟨_, hq2⟩ ↦
        hx q ⟨hq2, h0 ▸ le_antisymm (h0 ▸ monotone_cdf ν hq2.le) (cdf_nonneg ν _)⟩)
    rw [Measure.real, Measure.prod_apply hE_meas, (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left hE_meas)).mpr (hae.mono fun _ hx ↦
        restrict_Icc_realPIT_eq_zero ν measureReal_nonneg hx), ENNReal.toReal_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [Measure.real, le_antisymm (measure_mono (subset_univ _)) (measure_mono_ae ?_),
        measure_univ, ENNReal.toReal_one]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
        with p hp _
      exact (add_le_add_right (mul_le_of_le_one_left measureReal_nonneg hp.2) _).trans
        ((measureReal_Iio_add_singleton ν p.1).le.trans measureReal_le_one)
    · let q : ℝ := ν.quantile t; let c : ℝ := (t - ν.real (Iio q)) / ν.real {q}
      have h_q_Iio : ν.real (Iio q) ≤ t := ν.measureReal_Iio_quantile_le ht0
      have h_q_Iic : t ≤ ν.real (Iic q) := by simpa [cdf_eq_real] using ν.le_cdf_quantile ht1
      let g : ℝ → ℝ≥0∞ := fun x ↦
        (Iio q).indicator (fun _ ↦ 1) x + ({q} : Set ℝ).indicator (fun _ ↦ ENNReal.ofReal c) x
      have h_lt (x : ℝ) (hlt : x < q) : μ_u (Prod.mk x ⁻¹' E) = 1 := by
        have hcdf := (ν.lt_quantile_iff ht0 ht1).mp hlt
        rw [cdf_eq_real, ← measureReal_Iio_add_singleton ν x] at hcdf
        rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_right.mpr fun u hu ↦ by
          change ν.real (Iio x) + u * ν.real {x} ≤ t; nlinarith [measureReal_nonneg
            (μ := ν) (s := {x}), hu.2], Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      have h_gt (x : ℝ) (hx : ¬ (q < x ∧ cdf ν q = cdf ν x)) (hgt : q < x) : μ_u (Prod.mk x ⁻¹' E)
          = 0 := restrict_Icc_realPIT_eq_zero ν (h_q_Iic.trans (measureReal_mono
        (Iic_subset_Iio.mpr hgt))) ((by simpa [cdf_eq_real] using h_q_Iic : t ≤ cdf ν q).trans_lt
        ((monotone_cdf ν hgt.le).lt_of_ne fun heq ↦ hx ⟨hgt, heq⟩))
      have h_q_ae : ∀ᵐ x ∂ν, x = q → μ_u (Prod.mk x ⁻¹' E) = ENNReal.ofReal c := by
        by_cases hq0 : ν.real {q} = 0
        · have hne : ∀ᵐ x ∂ν, x ≠ q :=
            ae_iff.mpr (by simpa using (measureReal_eq_zero_iff (measure_ne_top ν {q})).mp hq0)
          exact hne.mono fun _ hxq h' ↦ (hxq h').elim
        · refine ae_of_all ν fun _ hxq ↦ ?_; subst hxq
          have hq_pos : 0 < ν.real {q} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq0)
          have hc1 : c ≤ 1 :=
            (div_le_one hq_pos).mpr (by linarith [measureReal_Iio_add_singleton ν q])
          rw [Measure.restrict_apply' measurableSet_Icc, show Prod.mk q ⁻¹' E ∩ Icc (0 : ℝ) 1 =
              Icc 0 c from ext fun u ↦ by
              simp only [E, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Icc, c]
              exact ⟨fun ⟨hE, h0, _⟩ ↦ ⟨h0, (le_div_iff₀ hq_pos).mpr (by linarith)⟩,
                fun ⟨h0, hc⟩ ↦ ⟨by linarith [(le_div_iff₀ hq_pos).mp hc], h0, hc.trans hc1⟩⟩,
            Real.volume_Icc, sub_zero]
      have h_ae : (fun x ↦ μ_u (Prod.mk x ⁻¹' E)) =ᵐ[ν] g := by
        filter_upwards [ν.ae_not_of_lt_of_cdf_eq q, h_q_ae] with x hx hxq
        rcases lt_trichotomy x q with hlt | rfl | hgt
        exacts [by simp [g, h_lt x hlt, hlt, hlt.ne], by simp [g, hxq rfl],
          by simp [g, h_gt x hx hgt, hgt.not_gt, hgt.ne']]
      rw [Measure.real, Measure.prod_apply hE_meas, lintegral_congr_ae h_ae]; dsimp only [g]
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
        lintegral_indicator_const measurableSet_Iio,
        lintegral_indicator_const (measurableSet_singleton q), one_mul, ENNReal.toReal_add
          (measure_ne_top ν _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr h_q_Iio)
          measureReal_nonneg)]
      change ν.real (Iio q) + c * ν.real {q} = t; by_cases hq0 : ν.real {q} = 0
      · rw [hq0, mul_zero, add_zero]
        exact le_antisymm h_q_Iio (by linarith [measureReal_Iio_add_singleton ν q])
      · dsimp [c]; field_simp [hq0]; ring

/-- **Probability integral transform uniformity**: `limitWeightedPValCDF Q V (V X Y) U` is
uniformly distributed on `[0, 1]` under `Q × Unif([0, 1])`, with or without atoms. -/
theorem measureReal_limitWeightedPValCDF_le_eq (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (V : 𝒳 → 𝒴 → ℝ) (hV : Measurable (Function.uncurry V)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Q.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).real
      {p : (𝒳 × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t} = t := by
  let ν : Measure ℝ := Q.map (Function.uncurry V)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hV .univ]; simp⟩
  rw [show {p : (𝒳 × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t} = Prod.map
        (Function.uncurry V) id ⁻¹' {q : ℝ × ℝ | ν.real (Iio q.1) + q.2 * ν.real {q.1} ≤ t} by
      ext ⟨_, _⟩; simp [limitWeightedPValCDF_eq_map_real Q V hV]; rfl, Measure.real,
    (MeasurePreserving.prod ⟨hV, rfl⟩ (MeasurePreserving.id _)).measure_preimage
      (measurableSet_le (measurable_realPIT ν) measurable_const).nullMeasurableSet,
    ← Measure.real, measureReal_realPIT_le_eq ν ht]

end PopulationLimit

/-! ### Section 4: Uniform p-value convergence (Lemma B.1 and Lemma C.3) -/

section PValConvergence

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma abs_randWeightedPValFromScores_sub_limit_le {n : ℕ} (Q : Measure (𝒳 × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (w_cal v_cal : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w_cal i)
    {w₀ M : ℝ} (hw₀ : w₀ ∈ Icc (0 : ℝ) M) (v : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |randWeightedPValFromScores w_cal v_cal w₀ v u - limitWeightedPValCDF Q V v u| ≤
      M / (∑ i : Fin (n + 1), w_cal i) +
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), w_cal i) - 1| +
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), if v_cal i < v then w_cal i else 0) -
          Q.real {z | V z.1 z.2 < v}| +
        |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), if v_cal i = v then w_cal i else 0) -
          Q.real {z | V z.1 z.2 = v}| := by
  let W := ∑ i : Fin (n + 1), w_cal i; let W_avg := ((n + 1 : ℕ) : ℝ)⁻¹ * W
  let S_lt := ∑ i : Fin (n + 1), if v_cal i < v then w_cal i else 0
  let S_eq := ∑ i : Fin (n + 1), if v_cal i = v then w_cal i else 0
  let G_lt := ((n + 1 : ℕ) : ℝ)⁻¹ * S_lt; let G_eq := ((n + 1 : ℕ) : ℝ)⁻¹ * S_eq
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hWw_pos : 0 < W + w₀ := add_pos_of_pos_of_nonneg hW_pos hw₀.1
  have hS_lt : 0 ≤ S_lt := Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw i).le, le_rfl]
  have hS_eq : 0 ≤ S_eq := Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw i).le, le_rfl]
  have hS_le : S_lt + S_eq * u ≤ W :=
    (add_le_add_right (mul_le_of_le_one_right hS_eq hu.2) _).trans (by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> linarith [(hw i).le])
  have h1 : |randWeightedPValFromScores w_cal v_cal w₀ v u - (S_lt + S_eq * u) / W| ≤ M / W := by
    have hnum : |u * W - (S_lt + S_eq * u)| ≤ W :=
      abs_le.mpr ⟨by nlinarith [hu.1, hu.2, hW_pos], by nlinarith [hu.1, hu.2, hW_pos]⟩
    rw [show randWeightedPValFromScores w_cal v_cal w₀ v u - (S_lt + S_eq * u) / W = w₀ * (u * W -
        (S_lt + S_eq * u)) / (W * (W + w₀)) by
        rw [randWeightedPValFromScores_def]
        change (S_lt + (w₀ + S_eq) * u) / (W + w₀) - (S_lt + S_eq * u) / W = _
        field_simp [hW_pos.ne', hWw_pos.ne']; ring,
      abs_div, abs_mul, abs_of_nonneg hw₀.1, abs_of_pos (mul_pos hW_pos hWw_pos)]
    exact (div_le_div₀ (mul_nonneg (hw₀.1.trans hw₀.2) hW_pos.le) (mul_le_mul hw₀.2 hnum
      (abs_nonneg _) (hw₀.1.trans hw₀.2)) (mul_pos hW_pos hW_pos)
      (by gcongr; linarith [hw₀.1])).trans_eq (by field_simp [hW_pos.ne'])
  have h2 : |(S_lt + S_eq * u) / W - (G_lt + G_eq * u)| ≤ |W_avg - 1| := by
    rw [show G_lt + G_eq * u = W_avg * ((S_lt + S_eq * u) / W) by
        dsimp only [G_lt, G_eq, S_lt, S_eq, W_avg]; field_simp [hW_pos.ne'],
      show (S_lt + S_eq * u) / W - W_avg * ((S_lt + S_eq * u) / W) =
        ((S_lt + S_eq * u) / W) * (1 - W_avg) by ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (div_nonneg (add_nonneg hS_lt (mul_nonneg hS_eq hu.1)) hW_pos.le)]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hW_pos).mpr hS_le) (abs_nonneg _)
  have h3 : |(G_lt + G_eq * u) - limitWeightedPValCDF Q V v u| ≤
      |G_lt - Q.real {z | V z.1 z.2 < v}| + |G_eq - Q.real {z | V z.1 z.2 = v}| := by
    rw [limitWeightedPValCDF_def, show (G_lt + G_eq * u) - (Q.real {z | V z.1 z.2 < v} +
        u * Q.real {z | V z.1 z.2 = v}) = (G_lt - Q.real {z | V z.1 z.2 < v}) +
        (G_eq - Q.real {z | V z.1 z.2 = v}) * u by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa [abs_mul, abs_of_nonneg hu.1] using mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
  exact ((abs_sub_le _ ((S_lt + S_eq * u) / W) _).trans (add_le_add h1
    ((abs_sub_le _ (G_lt + G_eq * u) _).trans (add_le_add h2 h3)))).trans_eq (by ring)

private lemma bddAbove_randWeightedPVal_diff {Q : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure Q]
    {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    (M : ℝ) {n : ℕ} (z : Fin (n + 1) → 𝒳 × 𝒴) :
    BddAbove {d : ℝ | ∃ v : ℝ, ∃ u ∈ Icc (0 : ℝ) 1, ∃ w₀ ∈ Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i ↦ w (z i).1)
        (fun i ↦ V (z i).1 (z i).2) w₀ v u - limitWeightedPValCDF Q V v u|} := by
  refine ⟨2, ?_⟩; rintro _ ⟨v, u, hu, w₀, hw₀, rfl⟩
  let v_cal : Fin (n + 1) → ℝ := fun i ↦ V (z i).1 (z i).2
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [randWeightedPValFromScores_nonneg (fun i ↦ hw (z i).1) v_cal hw₀.1 v hu.1,
      limitWeightedPValCDF_le_one Q V hV v hu.2]
  · linarith [randWeightedPValFromScores_le_one (fun i ↦ hw (z i).1) v_cal hw₀.1 v hu.2,
      limitWeightedPValCDF_nonneg Q V v hu.1]

private lemma abs_add_div_sub_div_le {S W w₀ a M : ℝ} (hW : 0 < W) (hw₀ : 0 ≤ w₀)
    (ha0 : 0 ≤ a) (haM : a ≤ M) : |(S + a) / (W + w₀) - S / (W + w₀)| ≤ M / W := by
  rw [show (S + a) / (W + w₀) - S / (W + w₀) = a / (W + w₀) by ring,
    abs_of_nonneg (div_nonneg ha0 (add_pos_of_pos_of_nonneg hW hw₀).le)]
  exact div_le_div₀ (ha0.trans haM) haM hW (by linarith)

private lemma tendsto_sSup_range_of_subset {α : Type*} [Nonempty α]
    {F : ℕ → α → ℝ} {D : ℕ → Set ℝ} (hD : Tendsto (fun n ↦ sSup (D n)) atTop (𝓝 0))
    (hmem : ∀ n a, |F n a| ∈ D n) (hbdd : ∀ n d, d ∈ D n → d ≤ 1) :
    Tendsto (fun n ↦ sSup (range fun a ↦ |F n a|)) atTop (𝓝 0) :=
  tendsto_sSup_of_nonneg_of_le hD (fun n ↦ ⟨_, ⟨Classical.arbitrary α, rfl⟩, abs_nonneg _⟩)
    (by rintro n _ ⟨a, rfl⟩; exact le_csSup ⟨1, hbdd n⟩ (hmem n a))

private lemma abs_sub_cdf_le_one {ν : Measure ℝ} {p v : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |p - cdf ν v| ≤ 1 := abs_le.mpr ⟨by linarith [cdf_le_one ν v], by linarith [cdf_nonneg ν v]⟩

section PValConvergenceTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {Z : ℕ → Ω → 𝒳 × 𝒴}
  (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, μ.map (Z i) = P)
  (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
include h hZ hmap hindep

private lemma tendsto_div_sum_weight_ae (M : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ M / ∑ i : Fin (n + 1), w (Z i ω).1) atTop (𝓝 0) := by
  filter_upwards [tendsto_avg_weight_ae h hZ hmap hindep] with ω hω
  have hnum : Tendsto (fun n : ℕ ↦ M * ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hdiv : Tendsto (fun n : ℕ ↦ (M * ((n + 1 : ℕ) : ℝ)⁻¹) /
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), w (Z i ω).1)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using Tendsto.div hnum hω one_ne_zero
  refine hdiv.congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ w (Z i ω).1) (n + 1)]
  field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]

/-- **Appendix B.4 Lemma B.1**: uniform almost-sure convergence of
`randWeightedPValFromScores` over `(v, u, w₀) ∈ ℝ × [0, 1] × [0, M]` to
`limitWeightedPValCDF Q V v u`. -/
theorem tendsto_sSup_randWeightedPValFromScores_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ |
        ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
          d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
            (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w₀ v u -
            limitWeightedPValCDF Q V v u|}) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right
  filter_upwards [tendsto_avg_weight_ae h hZ hmap hindep, tendsto_div_sum_weight_ae h hZ hmap hindep
    M, tendsto_sSup_weightedEmpiricalCDF_lt_fin_ae h hZ hmap hindep hV,
    tendsto_sSup_weightedEmpiricalMass_eq_fin_ae h hZ hmap hindep hV] with ω hω_W hω_div hω_lt hω_eq
  dsimp only [Function.uncurry] at hω_lt hω_eq
  have hω_W' : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w (Z i ω).1)
      atTop (𝓝 1) := hω_W.congr fun n ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ w (Z i ω).1) (n + 1)]
  refine tendsto_sSup_of_nonneg_of_le (by simpa only [sub_self, abs_zero, add_zero] using
      ((hω_div.add (hω_W'.sub_const 1).abs).add hω_lt).add hω_eq)
    (fun n ↦ ⟨_, ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, hM.le⟩, rfl⟩, abs_nonneg _⟩) ?_
  rintro n _ ⟨v, u, hu, w₀, hw₀, rfl⟩
  have h1 := abs_randWeightedPValFromScores_sub_limit_le Q V (fun i : Fin (n + 1) ↦ w (Z i ω).1)
    (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) (fun _ ↦ h.weight_pos _) hw₀ v hu
  have h_lt := le_csSup (bddAbove_emp_Q (Finset.univ : Finset (Fin (n + 1))) Q
    (fun i ↦ w (Z i ω).1) (fun _ ↦ h.weight_nonneg _) n (fun i t ↦ V (Z i ω).1 (Z i ω).2 < t)
    (fun t ↦ {z | V z.1 z.2 < t})) ⟨v, rfl⟩
  have h_eq := le_csSup (bddAbove_emp_Q (Finset.univ : Finset (Fin (n + 1))) Q
    (fun i ↦ w (Z i ω).1) (fun _ ↦ h.weight_nonneg _) n (fun i t ↦ V (Z i ω).1 (Z i ω).2 = t)
    (fun t ↦ {z | V z.1 z.2 = t})) ⟨v, rfl⟩
  dsimp only at h_lt h_eq; exact h1.trans (add_le_add (add_le_add le_rfl h_lt) h_eq)

/-- `Fin n`-indexed formulation of Lemma B.1. -/
theorem tendsto_sSup_randWeightedPValFromScores_nat_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ |
        ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
          d = |randWeightedPValFromScores (fun i : Fin n ↦ w (Z i ω).1)
            (fun i : Fin n ↦ V (Z i ω).1 (Z i ω).2) w₀ v u -
            limitWeightedPValCDF Q V v u|}) atTop (𝓝 0) :=
  (tendsto_sSup_randWeightedPValFromScores_ae h hZ hmap hindep hV hM).mono fun _ hω ↦
    (tendsto_add_atTop_iff_nat 1).mp hω

private lemma tendsto_sSup_le_add_rand_ae {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {M : ℝ} (hM : 0 < M) (D : Ω → ℕ → Set ℝ) (hne : ∀ ω n, (D ω n).Nonempty)
    (hbound : ∀ ω n d, d ∈ D ω n → ∃ v w₀, w₀ ∈ Icc (0 : ℝ) M ∧ ∃ g : ℝ,
      d = |g - Q.real {z | V z.1 z.2 < v}| ∧ |g - randWeightedPValFromScores
        (fun i : Fin (n + 1) ↦ w (Z i ω).1) (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w₀ v 0|
        ≤ M / ∑ i : Fin (n + 1), w (Z i ω).1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sSup (D ω n)) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure_right
  filter_upwards [tendsto_sSup_randWeightedPValFromScores_ae h hZ hmap hindep hV hM,
    tendsto_div_sum_weight_ae h hZ hmap hindep M] with ω hω_rand hω_div
  refine tendsto_sSup_of_nonneg_of_le (by simpa only [add_zero] using hω_div.add hω_rand)
    (fun n ↦ let ⟨d, hd⟩ := hne ω n; let ⟨_, _, _, _, heq, _⟩ := hbound ω n d hd
      ⟨d, hd, heq ▸ abs_nonneg _⟩) fun n d hd ↦ ?_
  obtain ⟨v, w₀, hw₀, g, rfl, h1⟩ := hbound ω n d hd; rw [← limitWeightedPValCDF_zero Q V v]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (le_csSup (bddAbove_randWeightedPVal_diff
    h.weight_nonneg hV M (fun i ↦ Z i ω)) ⟨v, 0, ⟨le_rfl, zero_le_one⟩, w₀, hw₀, rfl⟩))

/-- Uniform almost-sure convergence of `weightedPValFromScores` over `(v, w₀) ∈ ℝ × [0, M]` to
`Q.real {z | V z.1 z.2 < v}`. -/
theorem tendsto_sSup_weightedPValFromScores_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ | ∃ v : ℝ, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
        d = |weightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w₀ v -
          Q.real {z | V z.1 z.2 < v}|}) atTop (𝓝 0) := by
  refine tendsto_sSup_le_add_rand_ae h hZ hmap hindep hV hM _
    (fun _ _ ↦ ⟨_, 0, 0, ⟨le_rfl, hM.le⟩, rfl⟩) ?_
  rintro ω n _ ⟨v, w₀, hw₀, rfl⟩; refine ⟨v, w₀, hw₀, _, rfl, ?_⟩
  rw [weightedPValFromScores_def, randWeightedPValFromScores_def, mul_zero, add_zero]
  exact abs_add_div_sub_div_le
    (Finset.sum_pos (fun _ _ ↦ h.weight_pos _) Finset.univ_nonempty) hw₀.1 hw₀.1 hw₀.2

/-- **Appendix C.3 Lemma C.3** for `weightedPValFromScores` when
`Q.map (Function.uncurry V)` has no atoms (`NullSingletonClass`). -/
theorem tendsto_sSup_weightedPValFromScores_cdf_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ | ∃ v : ℝ, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
        d = |weightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w₀ v -
          cdf (Q.map (Function.uncurry V)) v|}) atTop (𝓝 0) :=
  have := h.isProbabilityMeasure_right
  (tendsto_sSup_weightedPValFromScores_ae h hZ hmap hindep hV hM).mono fun _ hω ↦ hω.congr fun _ ↦
    congrArg sSup <| ext fun _ ↦ by simp_rw [← limitWeightedPValCDF_zero Q V,
      limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV]

/-- Uniform almost-sure convergence of `auxWeightedPValFromScores` over
`(v_j, v_l, w_j) ∈ ℝ × ℝ × [0, M]` to `Q.real {z | V z.1 z.2 < v_l}`. -/
theorem tendsto_sSup_auxWeightedPValFromScores_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ | ∃ v_j v_l : ℝ, ∃ w_j ∈ Set.Icc (0 : ℝ) M,
        d = |auxWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w_j v_j v_l -
          Q.real {z | V z.1 z.2 < v_l}|}) atTop (𝓝 0) := by
  refine tendsto_sSup_le_add_rand_ae h hZ hmap hindep hV hM _
    (fun _ _ ↦ ⟨_, 0, 0, 0, ⟨le_rfl, hM.le⟩, rfl⟩) ?_
  rintro ω n _ ⟨vj, vl, wj, hwj, rfl⟩; refine ⟨vl, wj, hwj, _, rfl, ?_⟩
  rw [auxWeightedPValFromScores_def, randWeightedPValFromScores_def, mul_zero, add_zero]
  exact abs_add_div_sub_div_le (Finset.sum_pos (fun _ _ ↦ h.weight_pos _) Finset.univ_nonempty)
    hwj.1 (by split_ifs; exacts [hwj.1, le_rfl]) (by split_ifs; exacts [hwj.2, hwj.1.trans hwj.2])

/-- **Appendix C.3 Lemma C.3** for `auxWeightedPValFromScores` when
`Q.map (Function.uncurry V)` has no atoms (`NullSingletonClass`). -/
theorem tendsto_sSup_auxWeightedPValFromScores_cdf_ae {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup {d : ℝ | ∃ v_j v_l : ℝ, ∃ w_j ∈ Set.Icc (0 : ℝ) M,
        d = |auxWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z i ω).1)
          (fun i : Fin (n + 1) ↦ V (Z i ω).1 (Z i ω).2) w_j v_j v_l -
          cdf (Q.map (Function.uncurry V)) v_l|}) atTop (𝓝 0) :=
  have := h.isProbabilityMeasure_right
  (tendsto_sSup_auxWeightedPValFromScores_ae h hZ hmap hindep hV hM).mono fun _ hω ↦
    hω.congr fun _ ↦ congrArg sSup <| ext fun _ ↦ by simp_rw [← limitWeightedPValCDF_zero Q V,
      limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV]

/-- Indexed-family specialization of Lemma C.3 for
`weightedConformalPVal`. -/
theorem tendsto_sSup_weightedConformalPVal_indexed_ae {ι : Type*} [Nonempty ι]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))] {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    (X_test : ι → Ω → 𝒳) (c_test : ι → Ω → 𝒴) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun j : ι ↦
        |weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z i ω) (X_test j ω) (c_test j ω) -
          cdf (Q.map (Function.uncurry V)) (V (X_test j ω) (c_test j ω))|)) atTop (𝓝 0) :=
  have := h.isProbabilityMeasure_right
  (tendsto_sSup_weightedPValFromScores_cdf_ae h hZ hmap hindep hV hM).mono fun ω hω ↦
    tendsto_sSup_range_of_subset hω
      (fun _ j ↦ ⟨V (X_test j ω) (c_test j ω), w (X_test j ω), ⟨h.weight_nonneg _, hwM _⟩, rfl⟩)
      (fun _ _ ⟨_, _, hw₀, hd⟩ ↦ hd ▸ abs_sub_cdf_le_one (by
          rw [weightedPValFromScores_def]
          refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) hw₀.1)
            (add_nonneg (Finset.sum_nonneg fun _ _ ↦ h.weight_nonneg _) hw₀.1)
          split_ifs; exacts [h.weight_nonneg _, le_rfl])
        ((weightedPValFromScores_le_tieInclusivePValFromScores (fun _ ↦ h.weight_nonneg _) _
          hw₀.1 _).trans
          (tieInclusivePValFromScores_le_one (fun _ ↦ h.weight_nonneg _) _ hw₀.1 _)))

/-- Indexed-family specialization of Lemma C.3 for `auxWeightedPVal`. -/
theorem tendsto_sSup_auxWeightedPVal_indexed_ae {ι : Type*} [Nonempty ι]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))] {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    (X_test : ι → Ω → 𝒳) (c_test : ι → Ω → 𝒴) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup (Set.range fun p : ι × ι ↦
        |auxWeightedPVal w V (fun i : Fin (n + 1) ↦ Z i ω)
            (X_test p.1 ω) (c_test p.1 ω) (X_test p.2 ω) (c_test p.2 ω) -
          cdf (Q.map (Function.uncurry V)) (V (X_test p.2 ω) (c_test p.2 ω))|)) atTop (𝓝 0) :=
  have := h.isProbabilityMeasure_right
  (tendsto_sSup_auxWeightedPValFromScores_cdf_ae h hZ hmap hindep hV hM).mono fun ω hω ↦
    tendsto_sSup_range_of_subset hω
      (fun _ p ↦ ⟨V (X_test p.1 ω) (c_test p.1 ω), V (X_test p.2 ω) (c_test p.2 ω),
        w (X_test p.1 ω), ⟨h.weight_nonneg _, hwM _⟩, rfl⟩)
      (fun _ _ ⟨vj, vl, _, hwj, hd⟩ ↦ hd ▸ abs_sub_cdf_le_one
        (auxWeightedPValFromScores_nonneg (fun _ ↦ h.weight_nonneg _) _ hwj.1 vj vl)
        (auxWeightedPValFromScores_le_one (fun _ ↦ h.weight_nonneg _) _ hwj.1 vj vl))

end PValConvergenceTheorems

end PValConvergence

end Papers.arxiv_2307_09291

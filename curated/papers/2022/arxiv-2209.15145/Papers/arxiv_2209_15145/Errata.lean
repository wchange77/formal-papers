module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2209_15145.Defs

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witness

This module formalizes genuine-carrier counterexamples for every mathematical statement discrepancy
recorded in `README.md#formalization-notes` for *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`), together with a joint intended-domain multi-group conformal witness on
$\mathbb{R} \times \mathbb{R}$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.literalBatchMVPStep_nonneg_shift_counterexample`: over-covering
  grid predictors never decrease or calibrate under `literalBatchMVPStep` when shifts are
  restricted to $\Delta_t \in [1/m] \subseteq [0, 1]$.
* `Papers.arxiv_2209_15145.empirical_deriv_argmin_not_pinballRisk_min`: on a $3$-point empirical
  score distribution, the unique grid minimizer of $|\tilde{F}(v') - q|$ strictly fails to minimize
  empirical `pinballRisk`.
* `Papers.arxiv_2209_15145.card_mvpModelFinset_lt_counterexample`: strict inequality
  $|\mathcal{C}_1| = 2 < 4 = ((m + 1)^2 |\mathcal{G}|)^1$ due to empty-bucket and zero-shift patch
  collisions.
* `Papers.arxiv_2209_15145.multiplicative_chernoff_gt_one_counterexample`: failure of the
  two-sided $\exp(-\mu \eta^2 / 3)$ multiplicative Chernoff tail bound when $\eta > 1$.
* `Papers.arxiv_2209_15145.prob_measure_mult_chernoff_gt_one_counterexample`,
  `Papers.arxiv_2209_15145.prob_measure_cdf_mult_chernoff_gt_one_counterexample`: failure of both
  the deterministic and $(1 - \delta)$-high-probability empirical measure and empirical CDF bounds
  without $\eta \le 1$.
* `Papers.arxiv_2209_15145.intended_domain_conformal_witness`: non-degenerate overlapping
  multi-group conformal regression setup on $\mathbb{R} \times \mathbb{R}$ jointly satisfying all
  standing measurability, positivity, atomlessness, $[0, 1]$-support, and $1$-Lipschitz score
  hypotheses.

## Source correspondence

* `BatchMVP` (`alg:batch-quantile-multicalibrator`, `main.tex`,
  lines 576, 586, and 1496): `literalBatchMVPStep_nonneg_shift_counterexample`,
  `empirical_deriv_argmin_not_pinballRisk_min`.
* Reachable model count (`lem:total-num-models`, `main.tex`, lines 1374--1380):
  `card_mvpModelFinset_lt_counterexample`.
* Multiplicative Chernoff bounds (`thm:mult-chernoff-bound`, `lem:prob-measure-mult-chernoff`,
  `lem:prob-measure-cdf-mult-chernoff`, `main.tex`, lines 1074--1101):
  `multiplicative_chernoff_gt_one_counterexample`,
  `prob_measure_mult_chernoff_gt_one_counterexample`,
  `prob_measure_cdf_mult_chernoff_gt_one_counterexample`.

## Formalization Notes

* Formalizes concrete genuine-carrier counterexamples verifying every discrepancy documented in
  `README.md#formalization-notes` (`arXiv:2209.15145v1`).
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Private measure-theoretic building blocks on $[0, 1]$ -/

private noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := by
  refine ⟨?_⟩
  rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance instNullSingletonClassUnitUniform : NullSingletonClass unitUniform := by
  refine ⟨fun x ↦ ?_⟩
  rw [unitUniform, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private theorem unitUniform_supp_Icc : unitUniform (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Icc.compl,
    Set.compl_inter_self, measure_empty]

private theorem unitUniform_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniform.real (Set.Icc a b) = b - a := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [Measure.real, unitUniform, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem unitUniform_real_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitUniform.real (Set.Iic t) = t := by
  have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht1⟩⟩
  rw [Measure.real, unitUniform, Measure.restrict_apply measurableSet_Iic, hinter,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht0]

private theorem isLipschitzCondScore_unitUniform : IsLipschitzCondScore unitUniform 1 := by
  rw [isLipschitzCondScore_iff]
  intro τ τ' hτ0 hττ' hτ'1
  rw [unitUniform_real_Iic (hτ0.trans hττ') hτ'1, unitUniform_real_Iic hτ0 (hττ'.trans hτ'1),
    one_mul]

private theorem isContinuousUnitScoreKernel_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure ℝ} [NullSingletonClass ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsContinuousUnitScoreKernel (Kernel.const 𝒳 ν) :=
  ⟨fun _ ↦ by simpa using ‹NullSingletonClass ν›, fun _ ↦ by simpa using hsupp⟩

private theorem isLipschitzScoreKernel_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure ℝ} {ρ : ℝ} (hL : IsLipschitzCondScore ν ρ) :
    IsLipschitzScoreKernel (Kernel.const 𝒳 ν) ρ := by
  rw [isLipschitzScoreKernel_iff]
  intro x
  simpa using hL

private theorem compProd_const_real_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : ℝ) :
    (μ𝒳 ⊗ₘ Kernel.const 𝒳 ν).real {p : 𝒳 × ℝ | p.2 ≤ c} = ν.real (Set.Iic c) := by
  have heq : {p : 𝒳 × ℝ | p.2 ≤ c} = (Set.univ : Set 𝒳) ×ˢ Set.Iic c := by
    ext ⟨x, s⟩; simp
  rw [Measure.compProd_const, heq, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  rfl

private theorem pinballRisk_compProd_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q c : ℝ) :
    pinballRisk (μ𝒳 ⊗ₘ Kernel.const 𝒳 ν) q (fun _ ↦ c) =
      ∫ s, ProbabilityTheory.pinballLoss q s c ∂ν := by
  rw [pinballRisk_def, Measure.compProd_const]
  have h1 : (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 c) =
      fun p : 𝒳 × ℝ ↦ (fun _ : 𝒳 ↦ (1 : ℝ)) p.1 * ProbabilityTheory.pinballLoss q p.2 c := by
    ext p; simp
  rw [h1, integral_prod_mul (fun _ : 𝒳 ↦ (1 : ℝ)) (fun s : ℝ ↦ ProbabilityTheory.pinballLoss q s c)]
  simp

private theorem roundToGrid_div_nat {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    roundToGrid m ((k : ℝ) / (m : ℝ)) = (k : ℝ) / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [roundToGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, div_mul_cancel₀ _ hmr]
  have hnonneg : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
  rw [max_eq_right hnonneg]
  have hfloor : ⌊(k : ℝ) + 1 / 2⌋₊ = k := by
    refine (Nat.floor_eq_iff hnonneg).mpr ⟨by linarith, ?_⟩
    linarith
  rw [hfloor, min_eq_right hk]

private theorem bucketQuantileError_const_univ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] (q c v : ℝ) :
    bucketQuantileError 𝒮 q (fun _ ↦ c) v Set.univ =
      if v = c then (q - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ c}) ^ 2 else 0 := by
  by_cases hvc : v = c
  · subst hvc
    have hB : levelGroupSet (fun _ : 𝒳 ↦ v) v Set.univ ×ˢ (Set.univ : Set ℝ) = Set.univ := by
      ext ⟨x, s⟩; simp
    rw [bucketQuantileError_def, hB, ProbabilityTheory.cond_univ]
    simp [Measure.real]
  · have hB : levelGroupSet (fun _ : 𝒳 ↦ c) v Set.univ = ∅ := by
      ext x; simp [Ne.symm hvc]
    rw [bucketQuantileError_def, hB, Set.empty_prod]
    simp [Measure.real, hvc]

private theorem mul_quantileCalibError_const_univ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] (q c : ℝ) :
    𝒮.real ((Set.univ : Set 𝒳) ×ˢ (Set.univ : Set ℝ)) *
      quantileCalibError 𝒮 q (fun _ ↦ c) Set.univ =
      (q - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ c}) ^ 2 := by
  have hsub : Set.range (fun _ : 𝒳 ↦ c) ⊆ (({c} : Finset ℝ) : Set ℝ) := by
    rintro _ ⟨_, rfl⟩; simp
  rw [mul_quantileCalibError_eq_sum 𝒮 q (fun _ ↦ c) MeasurableSet.univ hsub,
    Finset.sum_singleton, bucketQuantileError_const_univ]
  simp

private theorem mvpSelectedPair_const_univ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {m : ℕ} {q c : ℝ}
    (hc : c ∈ unitGrid m) (hne : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ c} ≠ q) :
    mvpSelectedPair 𝒮 m q (fun _ : Fin 1 ↦ Set.univ) (fun _ ↦ c) = (c, 0) := by
  set vi := mvpSelectedPair 𝒮 m q (fun _ : Fin 1 ↦ Set.univ) (fun _ ↦ c)
  have hpos : 0 < (q - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ c}) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hle := le_bucketQuantileError_mvpSelectedPair 𝒮 m q (fun _ : Fin 1 ↦ Set.univ)
    (fun _ ↦ c) hc 0
  rw [bucketQuantileError_const_univ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    bucketQuantileError_const_univ] at hle
  have hfst : vi.1 = c := by
    by_contra hne_v
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_v] at hle
    linarith
  exact Prod.ext hfst (Subsingleton.elim vi.2 0)

/-! ### Counterexample 1a: Nonnegative shifts $\Delta_t \in [1/m]$ fail on over-covering models -/

/-- Under the literal nonnegative shift restriction $\Delta_t \in [1/m] \subseteq [0, 1]$ of
`alg:batch-quantile-multicalibrator` (`main.tex`, line 586), there exist an atomless
$1$-Lipschitz $[0, 1]$-supported conditional score kernel on $\mathbb{R}$, parameters
$m = 8\rho^2/\alpha$, $q, \alpha \in (0, 1)$, and an initial predictor $f : \mathbb{R} \to [0, 1]$
such that $f_0$ is not $\alpha$-approximately $q$-quantile multicalibrated, yet every iterate of
`literalBatchMVPStep` stays $\ge 1$ everywhere, never achieves $\alpha$-approximate $q$-quantile
multicalibration, and never decreases population `pinballRisk`. -/
theorem literalBatchMVPStep_nonneg_shift_counterexample :
    ∃ (μ𝒳 : Measure ℝ) (κ𝒮 : Kernel ℝ ℝ) (m : ℕ) (ρ q α : ℝ)
      (g : Fin 1 → Set ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ𝒳 ∧ NullSingletonClass μ𝒳 ∧
      IsMarkovKernel κ𝒮 ∧ IsContinuousUnitScoreKernel κ𝒮 ∧
      IsLipschitzScoreKernel κ𝒮 ρ ∧
      1 ≤ m ∧ (m : ℝ) = 8 * ρ ^ 2 / α ∧
      0 < q ∧ q < 1 ∧ 0 < α ∧ α < 1 ∧
      (∀ i, MeasurableSet (g i)) ∧ (∀ i, 0 < μ𝒳.real (g i)) ∧
      Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
      let f₀ := mvpInitModel m f
      ¬ IsApproxQuantileMulticalibrated 𝒮 q α g f₀ ∧
      (∀ t : ℕ, ∀ x : ℝ,
        1 ≤ ((literalBatchMVPStep 𝒮 m q α g)^[t] f₀) x) ∧
      (∀ t : ℕ,
        ¬ IsApproxQuantileMulticalibrated 𝒮 q α g
          ((literalBatchMVPStep 𝒮 m q α g)^[t] f₀)) ∧
      (∀ t : ℕ,
        pinballRisk 𝒮 q f₀ ≤
          pinballRisk 𝒮 q ((literalBatchMVPStep 𝒮 m q α g)^[t] f₀)) := by
  let μ𝒳 : Measure ℝ := unitUniform
  let κ𝒮 : Kernel ℝ ℝ := Kernel.const ℝ unitUniform
  let m : ℕ := 32
  let ρ : ℝ := 1
  let q : ℝ := 1 / 4
  let α : ℝ := 1 / 4
  let g : Fin 1 → Set ℝ := fun _ ↦ Set.univ
  let f : ℝ → ℝ := fun _ ↦ 1
  refine ⟨μ𝒳, κ𝒮, m, ρ, q, α, g, f, inferInstance, inferInstance, inferInstance,
    isContinuousUnitScoreKernel_const unitUniform_supp_Icc,
    isLipschitzScoreKernel_const isLipschitzCondScore_unitUniform,
    by decide, by norm_num [m, ρ, α], by norm_num [q], by norm_num [q],
    by norm_num [α], by norm_num [α], fun _ ↦ MeasurableSet.univ,
    fun _ ↦ by simp [g, Measure.real], measurable_const,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  let 𝒮 : Measure (ℝ × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hf₀_eq : mvpInitModel m f = fun _ : ℝ ↦ (1 : ℝ) := by
    ext x
    have hdiv : ((m : ℝ) / (m : ℝ)) = 1 := by norm_num [m]
    rw [mvpInitModel_apply, show f x = (m : ℝ) / (m : ℝ) from hdiv.symm,
      roundToGrid_div_nat (by decide) le_rfl, hdiv]
  have hnot_ge_one : ∀ c : ℝ, 1 ≤ c → ¬ IsApproxQuantileMulticalibrated 𝒮 q α g (fun _ ↦ c) := by
    intro c hc hcal
    have h0 := (isApproxQuantileMulticalibrated_iff.mp hcal) 0
    have hcdf : 𝒮.real {p : ℝ × ℝ | p.2 ≤ c} = 1 := by
      rw [compProd_const_real_le μ𝒳 unitUniform c,
        unit_score_Iic_of_one_le unitUniform_supp_Icc hc]
    rw [show g 0 = Set.univ from rfl, mul_quantileCalibError_const_univ 𝒮 q c, hcdf] at h0
    norm_num [q, α] at h0
  have hf₀_not : ¬ IsApproxQuantileMulticalibrated 𝒮 q α g (mvpInitModel m f) := by
    rw [hf₀_eq]
    exact hnot_ge_one 1 le_rfl
  have hiter_const : ∀ t : ℕ, ∃ c : ℝ, 1 ≤ c ∧
      (literalBatchMVPStep 𝒮 m q α g)^[t] (mvpInitModel m f) = fun _ ↦ c := by
    intro t
    induction t with
    | zero => exact ⟨1, le_rfl, hf₀_eq⟩
    | succ t ih =>
        rcases ih with ⟨c, hc1, htc⟩
        rw [Function.iterate_succ_apply', htc]
        have hnot_c : ¬ IsApproxQuantileMulticalibrated 𝒮 q α g (fun _ ↦ c) :=
          hnot_ge_one c hc1
        rcases literalBatchMVPStep_exists_nonneg_shift (m := m) hnot_c with ⟨Δ, hΔ, _, hstep⟩
        have hΔ0 : 0 ≤ Δ := (mem_Icc_of_mem_unitGrid hΔ).1
        rw [hstep]
        by_cases hc_eq : c = 1
        · subst hc_eq
          have hcdf1 : 𝒮.real {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} ≠ q := by
            rw [compProd_const_real_le μ𝒳 unitUniform 1,
              unit_score_Iic_of_one_le unitUniform_supp_Icc le_rfl]
            norm_num [q]
          have hvi : mvpSelectedPair 𝒮 m q g (fun _ ↦ 1) = (1, 0) :=
            mvpSelectedPair_const_univ 𝒮 (one_mem_unitGrid (by decide)) hcdf1
          have hBt : levelGroupSet (fun _ : ℝ ↦ (1 : ℝ))
              (mvpSelectedPair 𝒮 m q g (fun _ ↦ 1)).1
              (g (mvpSelectedPair 𝒮 m q g (fun _ ↦ 1)).2) = Set.univ := by
            rw [hvi]; ext x; simp [g]
          refine ⟨1 + Δ, by linarith, ?_⟩
          ext x; simp [hBt]
        · have hc_gt : 1 < c := lt_of_le_of_ne hc1 (Ne.symm hc_eq)
          have hv_le : (mvpSelectedPair 𝒮 m q g (fun _ ↦ c)).1 ≤ 1 :=
            (mem_Icc_of_mem_unitGrid (mvpSelectedPair_mem_unitGrid 𝒮 m q g (fun _ ↦ c))).2
          have hBt : levelGroupSet (fun _ : ℝ ↦ c)
              (mvpSelectedPair 𝒮 m q g (fun _ ↦ c)).1
              (g (mvpSelectedPair 𝒮 m q g (fun _ ↦ c)).2) = ∅ := by
            ext x
            simp only [mem_levelGroupSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hcv _
            linarith
          refine ⟨c, hc1, ?_⟩
          ext x; simp [hBt]
  refine ⟨hf₀_not, fun t x ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases hiter_const t with ⟨c, hc1, htc⟩
    rw [htc]
    exact hc1
  · rcases hiter_const t with ⟨c, hc1, htc⟩
    rw [htc]
    exact hnot_ge_one c hc1
  · rcases hiter_const t with ⟨c, hc1, htc⟩
    change pinballRisk 𝒮 q (mvpInitModel m f) ≤
      pinballRisk 𝒮 q ((literalBatchMVPStep 𝒮 m q α g)^[t] (mvpInitModel m f))
    rw [htc, hf₀_eq, pinballRisk_compProd_const μ𝒳 unitUniform q 1,
      pinballRisk_compProd_const μ𝒳 unitUniform q c]
    have hint1 : Integrable (fun s : ℝ ↦ ProbabilityTheory.pinballLoss q s 1) unitUniform := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (((measurable_pinballLoss_pair q).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
      have h0 : 0 ≤ ProbabilityTheory.pinballLoss q s 1 :=
        ProbabilityTheory.pinballLoss_nonneg ⟨by norm_num [q], by norm_num [q]⟩ s 1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact pinballLoss_le_one (by norm_num [q]) (by norm_num [q]) zero_le_one le_rfl hs.1 hs.2
    have hintc : Integrable (fun s : ℝ ↦ ProbabilityTheory.pinballLoss q s c) unitUniform := by
      refine Integrable.mono' (integrable_const c)
        (((measurable_pinballLoss_pair q).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
      have hsc : s ≤ c := hs.2.trans hc1
      have h0 : 0 ≤ ProbabilityTheory.pinballLoss q s c :=
        ProbabilityTheory.pinballLoss_nonneg ⟨by norm_num [q], by norm_num [q]⟩ s c
      rw [Real.norm_eq_abs, abs_of_nonneg h0, ProbabilityTheory.pinballLoss_eq_ite]
      split_ifs with hlt
      · dsimp only [q]; linarith [hs.1]
      · have hse : s = c := le_antisymm hsc (not_lt.mp hlt)
        subst hse; simp; linarith
    refine integral_mono_ae hint1 hintc ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_
    dsimp only
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [ProbabilityTheory.pinballLoss_self]
      exact ProbabilityTheory.pinballLoss_nonneg ⟨by norm_num [q], by norm_num [q]⟩ _ _
    · rw [ProbabilityTheory.pinballLoss_eq_ite, ProbabilityTheory.pinballLoss_eq_ite,
        ite_eq_left hs1, ite_eq_left (hs1.trans_le hc1)]
      dsimp only [q]
      linarith

/-! ### Counterexample 1b: Empirical `pinballRisk` vs. derivative-argmin (`main.tex:1496`) -/

/-- On a $3$-point empirical score distribution $\tilde{\mathcal{S}}_S$ with interior scores in
$(0, 1)$, $\Delta = 0$ is the strict unique minimizer of
$|\Pr_{(x, s) \sim \tilde{\mathcal{S}}_S \mid B_0}[s \le f_0(x) + \Delta] - q|$ over $[1/m]$,
yet $\Delta = 1 \in [1/m]$ achieves strictly lower empirical `pinballRisk` ($11/50 < 19/75$),
refuting the equivalence claimed in `main.tex`, line 1496. -/
theorem empirical_deriv_argmin_not_pinballRisk_min :
    ∃ (S : Fin 3 → ℝ × ℝ) (m : ℕ) (q α : ℝ) (g : Fin 1 → Set ℝ) (f : ℝ → ℝ),
      (∀ k, (S k).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (S k).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      1 ≤ m ∧ 0 < q ∧ q < 1 ∧ 0 < α ∧ α < 1 ∧
      (∀ i, MeasurableSet (g i)) ∧
      Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      let empS := empiricalScoreMeasure S
      let f₀ := mvpInitModel m f
      let B₀ := levelGroupSet f₀ 0 (g 0)
      ¬ IsApproxQuantileMulticalibrated empS q α g f₀ ∧
      (0 : ℝ) ∈ unitGrid m ∧ (1 : ℝ) ∈ unitGrid m ∧
      (∀ Δ ∈ unitGrid m, Δ ≠ 0 →
        |(empS[|B₀ ×ˢ Set.univ]).real {p : ℝ × ℝ | p.2 ≤ f₀ p.1 + 0} - q| <
          |(empS[|B₀ ×ˢ Set.univ]).real {p : ℝ × ℝ | p.2 ≤ f₀ p.1 + Δ} - q|) ∧
      pinballRisk empS q (patchModel f₀ B₀ 1) <
        pinballRisk empS q (literalBatchMVPStep empS m q α g f₀) := by
  let S : Fin 3 → ℝ × ℝ := ![(0, 1 / 10), (1 / 2, 9 / 10), (1, 9 / 10)]
  let m : ℕ := 1
  let q : ℝ := 2 / 5
  let α : ℝ := 1 / 10
  let g : Fin 1 → Set ℝ := fun _ ↦ Set.univ
  let f : ℝ → ℝ := fun _ ↦ 0
  refine ⟨S, m, q, α, g, f, ?_, by decide, by norm_num [q], by norm_num [q],
    by norm_num [α], by norm_num [α], fun _ ↦ MeasurableSet.univ,
    measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro k
    fin_cases k <;> norm_num [S]
  let empS : Measure (ℝ × ℝ) := empiricalScoreMeasure S
  have hf₀_eq : mvpInitModel m f = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x
    have hdiv : ((0 : ℕ) : ℝ) / (m : ℝ) = 0 := by simp
    rw [mvpInitModel_apply, show f x = ((0 : ℕ) : ℝ) / (m : ℝ) from hdiv.symm,
      roundToGrid_div_nat (by decide) (Nat.zero_le m), hdiv]
  have hcdf0 : empS.real {p : ℝ × ℝ | p.2 ≤ (0 : ℝ)} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (0 : ℝ)} :=
      measurableSet_le measurable_snd measurable_const
    rw [empiricalScoreMeasure_apply_real S hmeas, Fin.sum_univ_three]
    simp [S]
  have hcdf1 : empS.real {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} = 1 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} :=
      measurableSet_le measurable_snd measurable_const
    rw [empiricalScoreMeasure_apply_real S hmeas, Fin.sum_univ_three,
      Set.indicator_of_mem (show S 0 ∈ {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} by norm_num [S]),
      Set.indicator_of_mem (show S 1 ∈ {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} by norm_num [S]),
      Set.indicator_of_mem (show S 2 ∈ {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} by norm_num [S])]
    norm_num
  have hf₀_not : ¬ IsApproxQuantileMulticalibrated empS q α g (mvpInitModel m f) := by
    rw [hf₀_eq]
    intro hcal
    have h0 := (isApproxQuantileMulticalibrated_iff.mp hcal) 0
    rw [show g 0 = Set.univ from rfl, mul_quantileCalibError_const_univ empS q 0, hcdf0] at h0
    norm_num [q, α] at h0
  have hB₀_univ : levelGroupSet (mvpInitModel m f) 0 (g 0) = Set.univ := by
    rw [hf₀_eq]; ext x; simp [g]
  have hstrict_min : ∀ Δ ∈ unitGrid m, Δ ≠ 0 →
      |(empS[|levelGroupSet (mvpInitModel m f) 0 (g 0) ×ˢ Set.univ]).real
          {p : ℝ × ℝ | p.2 ≤ mvpInitModel m f p.1 + 0} - q| <
        |(empS[|levelGroupSet (mvpInitModel m f) 0 (g 0) ×ˢ Set.univ]).real
          {p : ℝ × ℝ | p.2 ≤ mvpInitModel m f p.1 + Δ} - q| := by
    intro Δ hΔ hΔ0
    rw [unitGrid_def, Finset.mem_image] at hΔ
    rcases hΔ with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k
    · exact absurd (by simp) hΔ0
    · rw [hB₀_univ, Set.univ_prod_univ, ProbabilityTheory.cond_univ, hf₀_eq]
      simp only [zero_add, Nat.cast_one, show (m : ℝ) = 1 from by norm_num [m], div_one]
      rw [hcdf0, hcdf1]
      norm_num [q]
  have hstep_eq :
      literalBatchMVPStep empS m q α g (mvpInitModel m f) = fun _ : ℝ ↦ (0 : ℝ) := by
    have hnot0 : ¬ IsApproxQuantileMulticalibrated empS q α g (fun _ ↦ 0) := hf₀_eq ▸ hf₀_not
    rw [hf₀_eq]
    rcases literalBatchMVPStep_exists_nonneg_shift (m := m) hnot0 with ⟨Δ, hΔ, hmin, hstep⟩
    have hvi : mvpSelectedPair empS m q g (fun _ ↦ 0) = (0, 0) :=
      mvpSelectedPair_const_univ empS (zero_mem_unitGrid m) (by rw [hcdf0]; norm_num [q])
    have hBt : levelGroupSet (fun _ : ℝ ↦ (0 : ℝ))
        (mvpSelectedPair empS m q g (fun _ ↦ 0)).1
        (g (mvpSelectedPair empS m q g (fun _ ↦ 0)).2) = Set.univ := by
      rw [hvi]; ext x; simp [g]
    have hΔ_zero : Δ = 0 := by
      by_contra hne
      have hlt := hstrict_min Δ hΔ hne
      rw [hB₀_univ, hf₀_eq] at hlt
      have hle := hmin 0 (zero_mem_unitGrid m)
      rw [hBt] at hle
      linarith
    rw [hstep, hΔ_zero, patchModel_zero]
  refine ⟨hf₀_not, zero_mem_unitGrid m, one_mem_unitGrid (by decide), hstrict_min, ?_⟩
  change pinballRisk empS q
      (patchModel (mvpInitModel m f) (levelGroupSet (mvpInitModel m f) 0 (g 0)) 1) <
    pinballRisk empS q (literalBatchMVPStep empS m q α g (mvpInitModel m f))
  rw [hB₀_univ, hstep_eq, hf₀_eq]
  have hpatch1 : patchModel (fun _ : ℝ ↦ (0 : ℝ)) Set.univ 1 = fun _ : ℝ ↦ (1 : ℝ) := by
    ext x; simp
  rw [hpatch1, pinballRisk_empiricalScoreMeasure S q measurable_const,
    pinballRisk_empiricalScoreMeasure S q measurable_const, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ProbabilityTheory.pinballLoss_eq_ite]
  norm_num [q]

/-- On $\mathcal{X} = \mathbb{R}$ with grid parameter $m = 1$, a single group
$g_0 = \mathbb{R}$, and initial predictor $f_0 \equiv 0$, the reachable candidate class
$\mathcal{C}_1$ after $t = 1$ round of grid-bucket patching has cardinality $|\mathcal{C}_1| = 2$
whereas $((m + 1)^2 |\mathcal{G}|)^1 = 4$, because empty-bucket patches ($v = 1 \notin
\mathrm{range}(f_0)$) and zero-shift patches ($v' = v = 0$) both leave $f_0$ unchanged, confirming
that the formula in `main.tex`, line 1378 is an upper bound $\le$ rather than an identity $=$. -/
theorem card_mvpModelFinset_lt_counterexample :
    ∃ (m t : ℕ) (g : Fin 1 → Set ℝ) (f : ℝ → ℝ),
      1 ≤ m ∧ 1 ≤ t ∧
      (∀ i, MeasurableSet (g i)) ∧
      Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      let f₀ := mvpInitModel m f
      (mvpModelFinset m g f₀ t).card = 2 ∧
      ((m + 1) ^ 2 * Fintype.card (Fin 1)) ^ t = 4 ∧
      (mvpModelFinset m g f₀ t).card < ((m + 1) ^ 2 * Fintype.card (Fin 1)) ^ t := by
  classical
  let m : ℕ := 1
  let t : ℕ := 1
  let g : Fin 1 → Set ℝ := fun _ ↦ Set.univ
  let f : ℝ → ℝ := fun _ ↦ 0
  let f₁ : ℝ → ℝ := fun _ ↦ 1
  refine ⟨m, t, g, f, by decide, by decide, fun _ ↦ MeasurableSet.univ,
    measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hf₀_eq : mvpInitModel m f = f := by
    ext x
    have hdiv : ((0 : ℕ) : ℝ) / (m : ℝ) = 0 := by simp
    rw [mvpInitModel_apply, show f x = ((0 : ℕ) : ℝ) / (m : ℝ) from hdiv.symm,
      roundToGrid_div_nat (by decide) (Nat.zero_le m), hdiv]
  have hgrid : ∀ u ∈ unitGrid m, u = 0 ∨ u = 1 := by
    intro u hu
    rw [unitGrid_def, Finset.mem_image] at hu
    rcases hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k
    · exact Or.inl (by simp)
    · exact Or.inr (by norm_num [m])
  have hset_eq : mvpModelFinset m g (mvpInitModel m f) 1 = {f, f₁} := by
    rw [hf₀_eq]
    ext h
    rw [mem_mvpModelFinset_succ_iff, mvpModelFinset_zero, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨ft, hft, v, hv, i, v', hv', rfl⟩
      rw [Finset.mem_singleton] at hft
      subst hft
      rcases hgrid v hv with rfl | rfl
      · have hB : levelGroupSet f 0 (g i) = Set.univ := by ext x; simp [f, g]
        rcases hgrid v' hv' with rfl | rfl
        · left; ext x; simp [hB]
        · right; ext x; simp [hB, f, f₁]
      · have hB : levelGroupSet f 1 (g i) = ∅ := by ext x; simp [f]
        left; ext x; simp [hB]
    · rintro (rfl | rfl)
      · exact ⟨f, Finset.mem_singleton_self f, 0, zero_mem_unitGrid m, 0, 0,
          zero_mem_unitGrid m, by simp⟩
      · refine ⟨f, Finset.mem_singleton_self f, 0, zero_mem_unitGrid m, 0, 1,
          one_mem_unitGrid (by decide), ?_⟩
        ext x; simp [f, f₁, g]
  have hf_ne : f ≠ f₁ := by
    intro h
    have h0 := congr_fun h 0
    norm_num [f, f₁] at h0
  have hcard : (mvpModelFinset m g (mvpInitModel m f) t).card = 2 := by
    dsimp only [t]
    rw [hset_eq, Finset.card_pair hf_ne]
  have hrhs : ((m + 1) ^ 2 * Fintype.card (Fin 1)) ^ t = 4 := by
    simp [m, t]
  exact ⟨hcard, hrhs, by omega⟩

/-! ### Counterexamples 3a--3c: Multiplicative Chernoff bounds without $\eta \le 1$ -/

/-- For $n = 1$ independent $[0, 1]$-valued random variable $X_0 = \mathbf{1}_{[0, 1/100]}$ under
the uniform distribution on $[0, 1]$ and $\eta = 99 > 1$, the mean is $\mu = 1 / 100$ and the
two-sided deviation probability is $\Pr[|X_0 - \mu| \ge \eta \mu] = 1 / 100$, strictly exceeding
$2 \exp(-\mu \eta^2 / 3) = 2 \exp(-3267 / 100) < 1 / 100$ (`main.tex`, lines 1076--1079). -/
theorem multiplicative_chernoff_gt_one_counterexample :
    ∃ (P : Measure ℝ) (X : Fin 1 → ℝ → ℝ) (η : ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < η ∧ 1 < η ∧
      let μ := ∑ i : Fin 1, ∫ ω, X i ω ∂P
      2 * Real.exp (-μ * η ^ 2 / 3) <
        P.real {ω : ℝ | η * μ ≤ |(∑ i : Fin 1, X i ω) - μ|} := by
  let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 100)
  let X : Fin 1 → ℝ → ℝ := fun _ ω ↦ A.indicator (1 : ℝ → ℝ) ω
  let η : ℝ := 99
  refine ⟨unitUniform, X, η, inferInstance, iIndepFun.of_subsingleton,
    fun _ ↦ measurable_const.indicator measurableSet_Icc, ?_, by norm_num [η],
    by norm_num [η], ?_⟩
  · intro _ ω
    by_cases hω : ω ∈ A <;> simp [X, hω]
  have hμ : (∑ i : Fin 1, ∫ ω, X i ω ∂unitUniform) = 1 / 100 := by
    rw [Fin.sum_univ_one]
    dsimp only [X]
    rw [integral_indicator_one measurableSet_Icc,
      unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hev : {ω : ℝ | η * (1 / 100) ≤ |(∑ i : Fin 1, X i ω) - 1 / 100|} = A := by
    ext ω
    rw [Set.mem_ofPred, Fin.sum_univ_one]
    dsimp only [X, η]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simp only [Pi.one_apply, hω, iff_true]
      norm_num
    · rw [Set.indicator_of_notMem hω]
      simp only [hω, iff_false]
      norm_num
  have hprob : unitUniform.real A = 1 / 100 := by
    dsimp only [A]
    rw [unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h16 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have h32 : (289 : ℝ) ≤ Real.exp 32 := by
    rw [show (32 : ℝ) = 16 + 16 by norm_num, Real.exp_add]
    nlinarith
  have hexp_le : Real.exp (-(1 / 100 : ℝ) * η ^ 2 / 3) ≤ (289 : ℝ)⁻¹ := by
    calc
      Real.exp (-(1 / 100 : ℝ) * η ^ 2 / 3)
          ≤ Real.exp (-32) := Real.exp_le_exp.mpr (by norm_num [η])
      _ = (Real.exp 32)⁻¹ := Real.exp_neg 32
      _ ≤ (289 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h32
  change 2 * Real.exp (-(∑ i : Fin 1, ∫ ω, X i ω ∂unitUniform) * η ^ 2 / 3) <
    unitUniform.real {ω : ℝ | η * (∑ i : Fin 1, ∫ ω, X i ω ∂unitUniform) ≤
      |(∑ i : Fin 1, X i ω) - ∑ i : Fin 1, ∫ ω, X i ω ∂unitUniform|}
  rw [hμ, hev, hprob]
  linarith

private theorem compProd_const_real_prod {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (B : Set 𝒳) (C : Set ℝ) :
    (μ𝒳 ⊗ₘ Kernel.const 𝒳 ν).real (B ×ˢ C) = μ𝒳.real B * ν.real C := by
  rw [Measure.compProd_const, Measure.real, Measure.real, Measure.real, Measure.prod_prod,
    ENNReal.toReal_mul]

private theorem log_four_hundred_bounds :
    1 ≤ Real.log (2 / (1 / 200 : ℝ)) ∧
      Real.sqrt (3 * Real.log (2 / (1 / 200 : ℝ)) * (1 / 100) / ((1 : ℕ) : ℝ)) ≤ 3 / 5 := by
  have hexp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_prod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, Real.exp_zero]
  have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2)]
  have hexp1_le : Real.exp 1 ≤ 400 := by
    have h1 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hlog_ge : 1 ≤ Real.log (2 / (1 / 200 : ℝ)) := by
    rw [show (2 : ℝ) / (1 / 200 : ℝ) = 400 by norm_num]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 400 := Real.log_le_log (Real.exp_pos 1) hexp1_le
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp4 : (9 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith
  have hexp12 : (400 : ℝ) ≤ Real.exp 12 := by
    rw [show (12 : ℝ) = 4 + 4 + 4 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith
  have hlog_le : Real.log (2 / (1 / 200 : ℝ)) ≤ 12 := by
    rw [show (2 : ℝ) / (1 / 200 : ℝ) = 400 by norm_num]
    calc
      Real.log 400 ≤ Real.log (Real.exp 12) := Real.log_le_log (by norm_num) hexp12
      _ = 12 := Real.log_exp 12
  refine ⟨hlog_ge, ?_⟩
  calc
    Real.sqrt (3 * Real.log (2 / (1 / 200 : ℝ)) * (1 / 100) / ((1 : ℕ) : ℝ))
        ≤ Real.sqrt ((3 / 5 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hsq : (3 / 5 : ℝ) ^ 2 = 36 / 100 := by norm_num
          push_cast
          linarith
    _ = 3 / 5 := Real.sqrt_sq (by norm_num)

/-- On an atomless $1$-Lipschitz $[0, 1]$-supported joint feature-score distribution
$\mathcal{S} = \mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$ with $n = 1$, region
$B = [0, 1/100]$, and $\delta = 1/200 \in (0, 1)$ (where
$\eta = \sqrt{3 \ln(2 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} > 1$), there exists a
$[0, 1]^2$-valued sample $S_0$ violating the empirical bucket-mass bound in `main.tex`, line 1086,
and moreover the event on which that bound holds has probability strictly less than $1 - \delta$
under $\mathcal{S}^n$. -/
theorem prob_measure_mult_chernoff_gt_one_counterexample :
    ∃ (μ𝒳 : Measure ℝ) (κ𝒮 : Kernel ℝ ℝ) (B : Set ℝ) (δ : ℝ) (S₀ : Fin 1 → ℝ × ℝ),
      IsProbabilityMeasure μ𝒳 ∧ NullSingletonClass μ𝒳 ∧
      IsMarkovKernel κ𝒮 ∧ IsContinuousUnitScoreKernel κ𝒮 ∧
      IsLipschitzScoreKernel κ𝒮 1 ∧
      MeasurableSet B ∧ 0 < δ ∧ δ < 1 ∧
      (∀ k, (S₀ k).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (S₀ k).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
      0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) ∧
      1 < Real.sqrt (3 * Real.log (2 / δ) /
        (((1 : ℕ) : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ∧
      Real.sqrt (3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ)) <
        |(empiricalScoreMeasure S₀).real (B ×ˢ (Set.univ : Set ℝ)) -
          𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ∧
      (Measure.pi fun _ : Fin 1 ↦ 𝒮).real
        {S : Fin 1 → ℝ × ℝ |
          |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) -
              𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ≤
            Real.sqrt (3 * Real.log (2 / δ) *
              𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ))} < 1 - δ := by
  let μ𝒳 : Measure ℝ := unitUniform
  let κ𝒮 : Kernel ℝ ℝ := Kernel.const ℝ unitUniform
  let B : Set ℝ := Set.Icc (0 : ℝ) (1 / 100)
  let δ : ℝ := 1 / 200
  let S₀ : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  refine ⟨μ𝒳, κ𝒮, B, δ, S₀, inferInstance, inferInstance, inferInstance,
    isContinuousUnitScoreKernel_const unitUniform_supp_Icc,
    isLipschitzScoreKernel_const isLipschitzCondScore_unitUniform,
    measurableSet_Icc, by norm_num [δ], by norm_num [δ],
    fun _ ↦ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  let 𝒮 : Measure (ℝ × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hpB : 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) = 1 / 100 := by
    rw [compProd_const_real_prod μ𝒳 unitUniform B Set.univ,
      unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num), probReal_univ]
    norm_num
  have hlog := log_four_hundred_bounds
  have hη_gt : 1 < Real.sqrt (3 * Real.log (2 / δ) /
      (((1 : ℕ) : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) := by
    rw [hpB, show (((1 : ℕ) : ℝ) * (1 / 100)) = 1 / 100 by norm_num]
    dsimp only [δ]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (3 * Real.log (2 / (1 / 200 : ℝ)) / (1 / 100)) := by
        refine Real.sqrt_lt_sqrt zero_le_one ?_
        linarith [hlog.1]
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hemp_of_mem : ∀ S : Fin 1 → ℝ × ℝ, (S 0).1 ∈ B →
      (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) = 1 := by
    intro S hSB
    have hmem : S 0 ∈ B ×ˢ (Set.univ : Set ℝ) := ⟨hSB, trivial⟩
    rw [empiricalScoreMeasure_apply_real S hB_prod, Fin.sum_univ_one,
      Set.indicator_of_mem hmem]
    norm_num
  have hS₀_fail : Real.sqrt (3 * Real.log (2 / δ) *
        𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ)) <
      |(empiricalScoreMeasure S₀).real (B ×ˢ (Set.univ : Set ℝ)) -
        𝒮.real (B ×ˢ (Set.univ : Set ℝ))| := by
    have hS₀B : (S₀ 0).1 ∈ B := ⟨le_rfl, by norm_num⟩
    rw [hpB, hemp_of_mem S₀ hS₀B]
    have habs : |(1 : ℝ) - 1 / 100| = 99 / 100 := by norm_num
    rw [habs]
    dsimp only [δ]
    linarith [hlog.2]
  let E_hit : Set (Fin 1 → ℝ × ℝ) := Set.univ.pi fun _ : Fin 1 ↦ B ×ˢ (Set.univ : Set ℝ)
  have hE_meas : MeasurableSet E_hit := MeasurableSet.univ_pi fun _ ↦ hB_prod
  have hsub_compl :
      {S : Fin 1 → ℝ × ℝ |
        |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) -
            𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ≤
          Real.sqrt (3 * Real.log (2 / δ) *
            𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ))} ⊆ E_hitᶜ := by
    intro S hgood hmem
    rw [Set.mem_ofPred, hpB, hemp_of_mem S (hmem 0 trivial).1] at hgood
    have habs : |(1 : ℝ) - 1 / 100| = 99 / 100 := by norm_num
    rw [habs] at hgood
    dsimp only [δ] at hgood
    linarith [hlog.2]
  have hP_hit : (Measure.pi fun _ : Fin 1 ↦ 𝒮).real E_hit = 1 / 100 := by
    rw [Measure.real, Measure.pi_pi, Fintype.prod_unique]
    exact hpB
  have hP_compl : (Measure.pi fun _ : Fin 1 ↦ 𝒮).real E_hitᶜ = 99 / 100 := by
    rw [probReal_compl_eq_one_sub hE_meas, hP_hit]
    norm_num
  have hmono := (measureReal_mono hsub_compl).trans_eq hP_compl
  refine ⟨by rw [hpB]; norm_num, hη_gt, hS₀_fail, ?_⟩
  exact hmono.trans_lt (by norm_num [δ])

/-- On an atomless $1$-Lipschitz $[0, 1]$-supported joint feature-score distribution
$\mathcal{S} = \mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$ with $n = 1$, region
$B = [0, 1/100]$, predictor $f \equiv 1$, and $\delta = 1/200 \in (0, 1)$, there exists a
$[0, 1]^2$-valued sample $S_0$ violating both empirical joint-CDF bounds in `main.tex`, line 1096,
and moreover the event on which even the looser outer bound holds has probability strictly less
than $1 - \delta$ under $\mathcal{S}^n$. -/
theorem prob_measure_cdf_mult_chernoff_gt_one_counterexample :
    ∃ (μ𝒳 : Measure ℝ) (κ𝒮 : Kernel ℝ ℝ) (B : Set ℝ) (f : ℝ → ℝ) (δ : ℝ)
      (S₀ : Fin 1 → ℝ × ℝ),
      IsProbabilityMeasure μ𝒳 ∧ NullSingletonClass μ𝒳 ∧
      IsMarkovKernel κ𝒮 ∧ IsContinuousUnitScoreKernel κ𝒮 ∧
      IsLipschitzScoreKernel κ𝒮 1 ∧
      MeasurableSet B ∧ Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < δ ∧ δ < 1 ∧
      (∀ k, (S₀ k).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (S₀ k).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
      let E := {p : ℝ × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
      0 < 𝒮.real E ∧
      1 < Real.sqrt (3 * Real.log (2 / δ) / (((1 : ℕ) : ℝ) * 𝒮.real E)) ∧
      Real.sqrt (3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ)) <
        |(empiricalScoreMeasure S₀).real E - 𝒮.real E| ∧
      (Measure.pi fun _ : Fin 1 ↦ 𝒮).real
        {S : Fin 1 → ℝ × ℝ |
          |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
            Real.sqrt (3 * Real.log (2 / δ) *
              𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ))} < 1 - δ := by
  let μ𝒳 : Measure ℝ := unitUniform
  let κ𝒮 : Kernel ℝ ℝ := Kernel.const ℝ unitUniform
  let B : Set ℝ := Set.Icc (0 : ℝ) (1 / 100)
  let f : ℝ → ℝ := fun _ ↦ 1
  let δ : ℝ := 1 / 200
  let S₀ : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  refine ⟨μ𝒳, κ𝒮, B, f, δ, S₀, inferInstance, inferInstance, inferInstance,
    isContinuousUnitScoreKernel_const unitUniform_supp_Icc,
    isLipschitzScoreKernel_const isLipschitzCondScore_unitUniform,
    measurableSet_Icc, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    by norm_num [δ], by norm_num [δ],
    fun _ ↦ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  let 𝒮 : Measure (ℝ × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
  have hE_eq : E = B ×ˢ Set.Iic (1 : ℝ) := by
    ext ⟨x, s⟩
    simp [E, f, and_comm]
  have hpB : 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) = 1 / 100 := by
    rw [compProd_const_real_prod μ𝒳 unitUniform B Set.univ,
      unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num), probReal_univ]
    norm_num
  have hpE : 𝒮.real E = 1 / 100 := by
    rw [hE_eq, compProd_const_real_prod μ𝒳 unitUniform B (Set.Iic 1),
      unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num),
      unitUniform_real_Iic zero_le_one le_rfl]
    norm_num
  have hlog := log_four_hundred_bounds
  have hη_gt : 1 < Real.sqrt (3 * Real.log (2 / δ) / (((1 : ℕ) : ℝ) * 𝒮.real E)) := by
    rw [hpE, show (((1 : ℕ) : ℝ) * (1 / 100)) = 1 / 100 by norm_num]
    dsimp only [δ]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (3 * Real.log (2 / (1 / 200 : ℝ)) / (1 / 100)) := by
        refine Real.sqrt_lt_sqrt zero_le_one ?_
        linarith [hlog.1]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact measurableSet_Icc.prod measurableSet_Iic
  have hemp_of_mem : ∀ S : Fin 1 → ℝ × ℝ, S 0 ∈ E → (empiricalScoreMeasure S).real E = 1 := by
    intro S hSE
    rw [empiricalScoreMeasure_apply_real S hE_meas, Fin.sum_univ_one, Set.indicator_of_mem hSE]
    norm_num
  have hS₀_fail : Real.sqrt (3 * Real.log (2 / δ) *
        𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ)) <
      |(empiricalScoreMeasure S₀).real E - 𝒮.real E| := by
    have hS₀E : S₀ 0 ∈ E := ⟨zero_le_one, ⟨le_rfl, by norm_num⟩⟩
    rw [hpB, hpE, hemp_of_mem S₀ hS₀E]
    have habs : |(1 : ℝ) - 1 / 100| = 99 / 100 := by norm_num
    rw [habs]
    dsimp only [δ]
    linarith [hlog.2]
  let E_hit : Set (Fin 1 → ℝ × ℝ) := Set.univ.pi fun _ : Fin 1 ↦ E
  have hEhit_meas : MeasurableSet E_hit := MeasurableSet.univ_pi fun _ ↦ hE_meas
  have hsub_compl :
      {S : Fin 1 → ℝ × ℝ |
        |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
          Real.sqrt (3 * Real.log (2 / δ) *
            𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / ((1 : ℕ) : ℝ))} ⊆ E_hitᶜ := by
    intro S hgood hmem
    rw [Set.mem_ofPred, hpB, hpE, hemp_of_mem S (hmem 0 trivial)] at hgood
    have habs : |(1 : ℝ) - 1 / 100| = 99 / 100 := by norm_num
    rw [habs] at hgood
    dsimp only [δ] at hgood
    linarith [hlog.2]
  have hP_hit : (Measure.pi fun _ : Fin 1 ↦ 𝒮).real E_hit = 1 / 100 := by
    rw [Measure.real, Measure.pi_pi, Fintype.prod_unique]
    exact hpE
  have hP_compl : (Measure.pi fun _ : Fin 1 ↦ 𝒮).real E_hitᶜ = 99 / 100 := by
    rw [probReal_compl_eq_one_sub hEhit_meas, hP_hit]
    norm_num
  have hmono := (measureReal_mono hsub_compl).trans_eq hP_compl
  refine ⟨by rw [hpE]; norm_num, hη_gt, hS₀_fail, ?_⟩
  exact hmono.trans_lt (by norm_num [δ])

/-! ### Joint intended-domain multi-group conformal witness -/

/-- Joint non-vacuity witness on the continuous feature-label space $\mathbb{R} \times \mathbb{R}$:
there exist an atomless feature distribution $\mu_{\mathcal{X}}$, a conditional label Markov kernel
$\kappa_{\mathcal{Y}}$, a measurable nonconformity score $s : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$, an overlapping two-group family $g : \mathrm{Fin}\,2 \to \mathrm{Set}\,\mathbb{R}$, a
non-constant measurable initial predictor $f : \mathbb{R} \to [0, 1]$, parameters $q, \alpha \in
(0, 1)$ and $\rho \ge 1$, and grid resolutions $m_1, m_2 \ge 1$ jointly satisfying all standing
positivity, atomlessness, $[0, 1]$-support, $\rho$-Lipschitz conditional score, and discretization
hypotheses of `BatchGCP` and `BatchMVP`. -/
theorem intended_domain_conformal_witness :
    ∃ (μ𝒳 : Measure ℝ) (κ𝒴 : Kernel ℝ ℝ) (s : ℝ × ℝ → ℝ)
      (g : Fin 2 → Set ℝ) (f : ℝ → ℝ) (q α ρ : ℝ) (m₁ m₂ : ℕ),
      IsProbabilityMeasure μ𝒳 ∧ NullSingletonClass μ𝒳 ∧
      IsMarkovKernel κ𝒴 ∧ Measurable s ∧
      IsMarkovKernel (scoreKernel κ𝒴 s) ∧
      IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s) ∧
      IsLipschitzScoreKernel (scoreKernel κ𝒴 s) ρ ∧
      IsScoreQuantile (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q q ∧
      (∀ i, MeasurableSet (g i)) ∧
      (∀ i, 0 < μ𝒳.real (g i)) ∧
      g 0 ≠ g 1 ∧ 0 < μ𝒳.real (g 0 ∩ g 1) ∧
      Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ f 0 ≠ f 1 ∧
      (1 / 4 : ℝ) ∈ predictionSet s f 1 ∧ (3 / 4 : ℝ) ∉ predictionSet s f 1 ∧
      0 < q ∧ q < 1 ∧ 0 < α ∧ α < 1 ∧ 1 ≤ ρ ∧
      1 ≤ m₁ ∧ (m₁ : ℝ) = 8 * ρ ^ 2 / α ∧
      1 ≤ m₂ ∧ (m₂ : ℝ) = ρ ^ 2 / (2 * α) := by
  let μ𝒳 : Measure ℝ := unitUniform
  let κ𝒴 : Kernel ℝ ℝ := Kernel.const ℝ unitUniform
  let s : ℝ × ℝ → ℝ := Prod.snd
  let g : Fin 2 → Set ℝ :=
    fun i ↦ if i = 0 then Set.Icc (0 : ℝ) (2 / 3) else Set.Icc (1 / 3 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ max 0 (min 1 (x / 2))
  let q : ℝ := 1 / 2
  let α : ℝ := 1 / 4
  let ρ : ℝ := 1
  let m₁ : ℕ := 32
  let m₂ : ℕ := 2
  have hsk : scoreKernel κ𝒴 s = Kernel.const ℝ unitUniform := by
    ext x : 1
    rw [scoreKernel_apply κ𝒴 measurable_snd x, Kernel.const_apply]
    exact Measure.map_id
  have hf_meas : Measurable f :=
    (by fun_prop : Continuous fun x : ℝ ↦ max 0 (min 1 (x / 2))).measurable
  refine ⟨μ𝒳, κ𝒴, s, g, f, q, α, ρ, m₁, m₂, inferInstance, inferInstance, inferInstance,
    measurable_snd, isMarkovKernel_scoreKernel κ𝒴 measurable_snd,
    hsk ▸ isContinuousUnitScoreKernel_const unitUniform_supp_Icc,
    hsk ▸ isLipschitzScoreKernel_const isLipschitzCondScore_unitUniform, ?_, ?_, ?_, ?_, ?_,
    hf_meas, fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    by norm_num [f], by rw [mem_predictionSet_iff]; norm_num [s, f],
    by rw [mem_predictionSet_iff]; norm_num [s, f],
    by norm_num [q], by norm_num [q], by norm_num [α], by norm_num [α], le_rfl,
    by decide, by norm_num [m₁, ρ, α], by decide, by norm_num [m₂, ρ, α]⟩
  · rw [isScoreQuantile_iff, hsk, compProd_const_real_le μ𝒳 unitUniform q,
      unitUniform_real_Iic (by norm_num [q]) (by norm_num [q])]
  · intro i
    by_cases hi : i = 0 <;> simp [g, hi, measurableSet_Icc]
  · intro i
    by_cases hi : i = 0
    · dsimp only [g, μ𝒳]
      rw [ite_eq_left hi, unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [g, μ𝒳]
      rw [ite_eq_right hi, unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num)]
      norm_num
  · intro hge
    have h0 : (0 : ℝ) ∈ g 0 := ⟨le_rfl, by norm_num⟩
    rw [hge] at h0
    dsimp only [g] at h0
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h0
    linarith [h0.1]
  · have hinter : g 0 ∩ g 1 = Set.Icc (1 / 3 : ℝ) (2 / 3) := by
      ext x
      dsimp only [g]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun hx ↦ ⟨hx.2.1, hx.1.2⟩, fun hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩,
        ⟨hx.1, by linarith [hx.2]⟩⟩⟩
    rw [hinter, unitUniform_real_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2209_15145

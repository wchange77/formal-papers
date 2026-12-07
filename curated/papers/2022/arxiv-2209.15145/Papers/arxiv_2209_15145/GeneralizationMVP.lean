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

public import Papers.arxiv_2209_15145.Algorithms
public import Papers.arxiv_2209_15145.EmpiricalCalibration
import Mathlib.NumberTheory.ZetaValues

/-!
# Generalization of `BatchMVP`

This module formalizes the reachable model-class cardinality bound and the uniform out-of-sample
quantile multicalibration bound (together with its stopping-time, $(T + 1)$-indexed, and conformal
prediction-set corollaries) for `BatchMVP` from *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`), proved under standard Lean axioms. The finite-sample halting complexity
theorem is formalized in `Papers/arxiv_2209_15145/SampleComplexityMVP.lean`.

## Main declarations

* `Papers.arxiv_2209_15145.card_mvpModelFinset_le`,
  `Papers.arxiv_2209_15145.card_mvpModelFinset_le_four_mul`: cardinality upper bounds
  $|\mathcal{C}_t| \le ((m + 1)^2 |\mathcal{G}|)^t \le (4 m^2 |\mathcal{G}|)^t$ for the
  dataset-independent reachable model class $\mathcal{C}_t$.
* `Papers.arxiv_2209_15145.batchMVPAlphaPrime`,
  `Papers.arxiv_2209_15145.batchMVPLiteralAlphaPrime`,
  `Papers.arxiv_2209_15145.batchMVPAlphaPrime_le_literal`,
  `Papers.arxiv_2209_15145.batchMVPAlphaPrime_mono_T`: the $\ln$-corrected and literal
  out-of-sample quantile multicalibration error tolerances $\alpha'$ for $T$ rounds.
* `Papers.arxiv_2209_15145.batchMVP_alpha_prime_uniform_event`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_stopping_bound`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_bound`,
  `Papers.arxiv_2209_15145.batchMVP_literal_alpha_prime_stopping_bound`,
  `Papers.arxiv_2209_15145.batchMVP_literal_alpha_prime_bound`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_stopping_bound_all_rounds`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_bound_all_rounds`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_stopping_predictionSet_bound`,
  `Papers.arxiv_2209_15145.batchMVP_alpha_prime_predictionSet_bound`: high-probability uniform
  out-of-sample quantile multicalibration and conformal prediction-set coverage guarantees.

## Source correspondence

* Reachable model count (`lem:total-num-models`, `main.tex`,
  lines 1374--1380): `card_mvpModelFinset_le`, `card_mvpModelFinset_le_four_mul`.
* Out-of-sample `BatchMVP` generalization bound (`thm:BatchMVP_alpha_prime_bound`, `main.tex`,
  lines 660--666 and 1313--1356): `batchMVPAlphaPrime`, `batchMVPLiteralAlphaPrime`,
  `batchMVPAlphaPrime_le_literal`, `batchMVPAlphaPrime_mono_T`,
  `batchMVP_alpha_prime_uniform_event`, `batchMVP_alpha_prime_stopping_bound`,
  `batchMVP_alpha_prime_bound`, `batchMVP_literal_alpha_prime_stopping_bound`,
  `batchMVP_literal_alpha_prime_bound`, `batchMVP_alpha_prime_stopping_bound_all_rounds`,
  `batchMVP_alpha_prime_bound_all_rounds`, `batchMVP_alpha_prime_stopping_predictionSet_bound`,
  `batchMVP_alpha_prime_predictionSet_bound`.

## Formalization Notes

* In `thm:BatchMVP_alpha_prime_bound` (`main.tex`, lines 664 and 1348), the second additive term
  omits `\ln` before `(\frac{4\pi^2 T^2}{3\delta})`. We define both the $\ln$-corrected
  `batchMVPAlphaPrime` and the literal `batchMVPLiteralAlphaPrime`, prove
  `batchMVPAlphaPrime_le_literal`, and derive both bounds for $1 \le T$ as well as a $(T + 1)$-
  indexed variant `batchMVP_alpha_prime_bound_all_rounds` covering $T = 0$ without invoking
  $\ln(0)$.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-! ### Private probability, measurability, and comparison helpers -/

section InternalHelpers

private theorem measureReal_mono_any {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (hAB : A ⊆ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono hAB)

private theorem probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G) :
    P.real Gᶜ = 1 - P.real G := by
  have hle : P G ≤ 1 := (measure_mono (Set.subset_univ G)).trans_eq measure_univ
  rw [Measure.real, Measure.real, measure_compl hG (measure_ne_top P G), measure_univ,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem measure_le_ofReal_of_real_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {c : ℝ} (h : P.real A ≤ c) :
    P A ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]; exact ENNReal.ofReal_le_ofReal h

private theorem prob_biInter_compl_le {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset α} (hs : s.Nonempty) {E : α → Set Ω} {δ : ℝ}
    (hE : ∀ a ∈ s, P (E a)ᶜ ≤ ENNReal.ofReal (δ / (s.card : ℝ))) :
    P (⋂ a ∈ s, E a)ᶜ ≤ ENNReal.ofReal δ := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [show (⋂ a ∈ s, E a)ᶜ = ⋃ a ∈ s, (E a)ᶜ by simp]
  calc P (⋃ a ∈ s, (E a)ᶜ) ≤ ∑ a ∈ s, P (E a)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ s, ENNReal.ofReal (δ / (s.card : ℝ)) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal ((s.card : ℝ) * (δ / (s.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal δ := by rw [mul_div_cancel₀ _ hc_pos.ne']

private theorem measurable_empiricalScoreMeasure_real {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E := by
  have heq : (fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E) =
      fun S ↦ ((n : ℝ))⁻¹ * ∑ k : Fin n, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) := by
    ext S; exact empiricalScoreMeasure_apply_real S hE
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator hE).comp (measurable_pi_apply k))

private theorem measurable_emp_bucketQuantileError {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {h : 𝒳 → ℝ} (hh : Measurable h) (v : ℝ) {G : Set 𝒳}
    (hG : MeasurableSet G) (q : ℝ) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦
      bucketQuantileError (empiricalScoreMeasure S) q h v G := by
  let B := levelGroupSet h v G ×ˢ (Set.univ : Set ℝ)
  let F := {p : 𝒳 × ℝ | p.2 ≤ h p.1}
  have hB : MeasurableSet B := (measurableSet_levelGroupSet hh v hG).prod MeasurableSet.univ
  have hF : MeasurableSet F := measurableSet_le measurable_snd (hh.comp measurable_fst)
  have heq : (fun S : Fin n → 𝒳 × ℝ ↦ bucketQuantileError (empiricalScoreMeasure S) q h v G) =
      fun S ↦ (empiricalScoreMeasure S).real B *
        (q - ((empiricalScoreMeasure S).real B)⁻¹ *
          (empiricalScoreMeasure S).real (B ∩ F)) ^ 2 := by
    ext S; rw [bucketQuantileError_def]
    change (empiricalScoreMeasure S).real B * (q - ((empiricalScoreMeasure S)[|B]).real F) ^ 2 =
      (empiricalScoreMeasure S).real B *
        (q - ((empiricalScoreMeasure S).real B)⁻¹ * (empiricalScoreMeasure S).real (B ∩ F)) ^ 2
    congr 3
    by_cases h0 : (empiricalScoreMeasure S).real B = 0
    · have hm0 : empiricalScoreMeasure S B = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
      rw [h0]; simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hm0, Measure.real]
    · have hr : ((empiricalScoreMeasure S)[|B]).real F * (empiricalScoreMeasure S).real B =
          (empiricalScoreMeasure S).real (B ∩ F) := by
        simp only [Measure.real, ← ENNReal.toReal_mul,
          ProbabilityTheory.cond_mul_eq_inter hB F (empiricalScoreMeasure S)]
      exact ((inv_mul_eq_iff_eq_mul₀ h0).mpr (hr.symm.trans (mul_comm _ _))).symm
  rw [heq]
  exact (measurable_empiricalScoreMeasure_real hB).mul
    ((measurable_const.sub ((measurable_empiricalScoreMeasure_real hB).inv.mul
      (measurable_empiricalScoreMeasure_real (hB.inter hF)))).pow_const 2)

private theorem measurable_goodCell_bucketQuantileError {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) {n : ℕ} [NeZero n] {h : 𝒳 → ℝ} (hh : Measurable h)
    (v : ℝ) {G : Set 𝒳} (hG : MeasurableSet G) (q c : ℝ) :
    MeasurableSet {S : Fin n → 𝒳 × ℝ |
      |bucketQuantileError 𝒮 q h v G -
          bucketQuantileError (empiricalScoreMeasure S) q h v G| ≤ c} :=
  measurableSet_le (continuous_abs.measurable.comp
    (measurable_const.sub (measurable_emp_bucketQuantileError hh v hG q))) measurable_const

private theorem hasSum_zeta_two_shift :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa [Finset.sum_range_one, add_comm] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private theorem six_lt_pi_sq : (6 : ℝ) < Real.pi ^ 2 := by
  have hge := hasSum_zeta_two_shift.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  rw [hasSum_zeta_two_shift.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hge
  norm_num at hge; linarith

private theorem measurable_scoreSample {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) {n : ℕ} :
    Measurable (scoreSample s : (Fin n → 𝒳 × 𝒴) → Fin n → 𝒳 × ℝ) := by
  rw [measurable_pi_iff]; intro k
  have heq : (fun D : Fin n → 𝒳 × 𝒴 ↦ scoreSample s D k) = fun D ↦ ((D k).1, s (D k)) :=
    funext fun D ↦ scoreSample_apply s D k
  rw [heq]
  exact (measurable_fst.comp (measurable_pi_apply k)).prodMk (hs.comp (measurable_pi_apply k))

private theorem map_scoreSample_pi {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).map (scoreSample s) =
      Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ scoreKernel κ𝒴 s := by
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  let φ : 𝒳 × 𝒴 → 𝒳 × ℝ := fun z ↦ (z.1, s z)
  have hφ : Measurable φ := measurable_fst.prodMk hs
  have hmap := compProd_scoreKernel_eq_map μ𝒳 κ𝒴 hs
  symm; refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_scoreSample hs) (MeasurableSet.univ_pi hA)]
  have hpre : (scoreSample s : (Fin n → 𝒳 × 𝒴) → Fin n → 𝒳 × ℝ) ⁻¹' (Set.univ.pi A) =
      Set.univ.pi (fun k : Fin n ↦ φ ⁻¹' A k) := by ext D; simp [φ]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hmap, Measure.map_apply hφ (hA k)]

private theorem isApproxQuantileMulticalibrated_mono {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    {𝒮 : Measure (𝒳 × ℝ)} {q α₁ α₂ : ℝ} {g : ι → Set 𝒳} {f : 𝒳 → ℝ}
    (hα : α₁ ≤ α₂) (hcal : IsApproxQuantileMulticalibrated 𝒮 q α₁ g f) :
    IsApproxQuantileMulticalibrated 𝒮 q α₂ g f := by
  rw [isApproxQuantileMulticalibrated_iff] at hcal ⊢; exact fun i ↦ (hcal i).trans hα

private theorem sum_unitGrid_bucket_mass_le_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {m : ℕ} {h : 𝒳 → ℝ} (hh : Measurable h) {G : Set 𝒳} (hG : MeasurableSet G) :
    ∑ v ∈ unitGrid m, 𝒮.real (levelGroupSet h v G ×ˢ (Set.univ : Set ℝ)) ≤ 1 := by
  let E : ℝ → Set (𝒳 × ℝ) := fun v ↦ levelGroupSet h v G ×ˢ (Set.univ : Set ℝ)
  have hdisj : Set.PairwiseDisjoint (unitGrid m : Set ℝ) E := fun v₁ _ v₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    exact fun p hp₁ hp₂ ↦
      hne (((mem_levelGroupSet_iff.mp hp₁.1).1).symm.trans (mem_levelGroupSet_iff.mp hp₂.1).1)
  have heq : ∑ v ∈ unitGrid m, 𝒮.real (E v) = 𝒮.real (⋃ v ∈ unitGrid m, E v) := by
    simp only [Measure.real]
    rw [measure_biUnion_finset hdisj fun v _ ↦ (measurableSet_levelGroupSet hh v hG).prod .univ,
      ENNReal.toReal_sum fun v _ ↦ measure_ne_top 𝒮 _]
  rw [heq]; exact measureReal_le_one

private theorem sum_unitGrid_sqrt_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {m : ℕ} (hm : 1 ≤ m) {h : 𝒳 → ℝ} (hh : Measurable h) {G : Set 𝒳} (hG : MeasurableSet G) :
    ∑ v ∈ unitGrid m, Real.sqrt (𝒮.real (levelGroupSet h v G ×ˢ (Set.univ : Set ℝ))) ≤
      Real.sqrt (2 * (m : ℝ)) := by
  let p : ℝ → ℝ := fun v ↦ 𝒮.real (levelGroupSet h v G ×ˢ (Set.univ : Set ℝ))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (unitGrid m) (fun _ ↦ (1 : ℝ)) (fun v ↦ √(p v))
  have hones : ∑ _v ∈ unitGrid m, (1 : ℝ) ^ 2 = (m : ℝ) + 1 := by simp [card_unitGrid hm]
  have hsq : ∑ v ∈ unitGrid m, (√(p v)) ^ 2 = ∑ v ∈ unitGrid m, p v :=
    Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt measureReal_nonneg
  have hsum1 : ∑ v ∈ unitGrid m, p v ≤ 1 := sum_unitGrid_bucket_mass_le_one 𝒮 hh hG
  have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod : (∑ v ∈ unitGrid m, √(p v)) ^ 2 ≤ 2 * (m : ℝ) := calc
    (∑ v ∈ unitGrid m, √(p v)) ^ 2 = (∑ v ∈ unitGrid m, 1 * √(p v)) ^ 2 := by simp
    _ ≤ (∑ _v ∈ unitGrid m, (1 : ℝ) ^ 2) * (∑ v ∈ unitGrid m, (√(p v)) ^ 2) := hcs
    _ ≤ ((m : ℝ) + 1) * 1 := by
        rw [hones, hsq]
        exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ ≤ 2 * (m : ℝ) := by linarith
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hprod

private theorem mvpInitModel_mem_mvpModelFinset {𝒳 ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) :
    ∀ t : ℕ, f₀ ∈ mvpModelFinset m g f₀ t
  | 0 => by simp
  | t + 1 => mvpModelFinset_subset_succ m g f₀ t (mvpInitModel_mem_mvpModelFinset m g f₀ t)

end InternalHelpers

/-! ### Lemma D.10: Cardinality upper bound on reachable model class $\mathcal{C}_t$ -/

section ReachableModelCount

/-- Lemma D.10 (`lem:total-num-models`, `main.tex`, lines 1374--1380): the reachable model class
$\mathcal{C}_t$ after $t$ rounds of grid-bucket patching satisfies
$|\mathcal{C}_t| \le ((m + 1)^2 |\mathcal{G}|)^t$. -/
theorem card_mvpModelFinset_le {𝒳 ι : Type*} [Fintype ι]
    (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) (t : ℕ) :
    (mvpModelFinset m g f₀ t).card ≤ ((m + 1) ^ 2 * Fintype.card ι) ^ t := by
  classical
  induction t with
  | zero => rw [mvpModelFinset_zero, Finset.card_singleton, pow_zero]
  | succ t ih =>
      let S := mvpModelFinset m g f₀ t ×ˢ (unitGrid m ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m)
      have hsub : mvpModelFinset m g f₀ (t + 1) ⊆ S.image
          fun p ↦ patchModel p.1 (levelGroupSet p.1 p.2.1 (g p.2.2.1)) (p.2.2.2 - p.2.1) := by
        intro h hh; rw [mem_mvpModelFinset_succ_iff] at hh
        rcases hh with ⟨ft, hft, v, hv, i, v', hv', rfl⟩
        exact Finset.mem_image.mpr ⟨(ft, v, i, v'), Finset.mem_product.mpr ⟨hft,
          Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨Finset.mem_univ i, hv'⟩⟩⟩, rfl⟩
      have hS_card : S.card ≤ (mvpModelFinset m g f₀ t).card * ((m + 1) ^ 2 * Fintype.card ι) := by
        dsimp only [S]
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ]
        have hu := card_unitGrid_le m
        calc (mvpModelFinset m g f₀ t).card *
              ((unitGrid m).card * (Fintype.card ι * (unitGrid m).card))
            ≤ (mvpModelFinset m g f₀ t).card * ((m + 1) * (Fintype.card ι * (m + 1))) := by gcongr
          _ = (mvpModelFinset m g f₀ t).card * ((m + 1) ^ 2 * Fintype.card ι) := by ring
      calc (mvpModelFinset m g f₀ (t + 1)).card
          ≤ S.card := (Finset.card_le_card hsub).trans Finset.card_image_le
        _ ≤ ((m + 1) ^ 2 * Fintype.card ι) ^ t * ((m + 1) ^ 2 * Fintype.card ι) :=
            hS_card.trans (Nat.mul_le_mul_right _ ih)
        _ = ((m + 1) ^ 2 * Fintype.card ι) ^ (t + 1) := (pow_succ _ _).symm

/-- For $1 \le m$, the reachable model class $\mathcal{C}_t$ satisfies
$|\mathcal{C}_t| \le (4 m^2 |\mathcal{G}|)^t$. -/
theorem card_mvpModelFinset_le_four_mul {𝒳 ι : Type*} [Fintype ι]
    {m : ℕ} (hm : 1 ≤ m) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) (t : ℕ) :
    (mvpModelFinset m g f₀ t).card ≤ (4 * m ^ 2 * Fintype.card ι) ^ t := by
  refine (card_mvpModelFinset_le m g f₀ t).trans (Nat.pow_le_pow_left ?_ t)
  have hm1 : m + 1 ≤ 2 * m := by omega
  calc (m + 1) ^ 2 * Fintype.card ι ≤ (2 * m) ^ 2 * Fintype.card ι := by gcongr
    _ = 4 * m ^ 2 * Fintype.card ι := by ring

private theorem card_mvpModelFinset_triple_le {𝒳 ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) (t : ℕ) :
    1 ≤ (mvpModelFinset m g f₀ t ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m).card ∧
      (mvpModelFinset m g f₀ t ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m).card ≤
        (4 * m ^ 2 * Fintype.card ι) ^ (t + 1) := by
  have hne : (mvpModelFinset m g f₀ t ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m).Nonempty :=
    ⟨(f₀, Classical.arbitrary ι, 0), Finset.mem_product.mpr
      ⟨mvpInitModel_mem_mvpModelFinset m g f₀ t,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, zero_mem_unitGrid m⟩⟩⟩
  refine ⟨Finset.one_le_card.mpr hne, ?_⟩
  rw [Finset.card_product, Finset.card_product, Finset.card_univ]
  have h1 := card_mvpModelFinset_le_four_mul hm g f₀ t
  have h2 : (unitGrid m).card ≤ 2 * m := (card_unitGrid_le m).trans (by omega)
  have h3 : 2 * m ≤ 4 * m ^ 2 := by nlinarith
  calc (mvpModelFinset m g f₀ t).card * (Fintype.card ι * (unitGrid m).card)
      ≤ (4 * m ^ 2 * Fintype.card ι) ^ t * (Fintype.card ι * (4 * m ^ 2)) := by gcongr; omega
    _ = (4 * m ^ 2 * Fintype.card ι) ^ (t + 1) := by
        rw [pow_succ (4 * m ^ 2 * Fintype.card ι) t]; ring

private theorem mvp_base_eq {m d : ℕ} {α ρ : ℝ} (hα : α ≠ 0) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) :
    ((4 * m ^ 2 * d : ℕ) : ℝ) = ρ ^ 4 * (d : ℝ) / α ^ 2 := by
  have hm_sq : (m : ℝ) ^ 2 = ρ ^ 4 / (4 * α ^ 2) := by rw [hm_eq]; ring
  push_cast; rw [hm_sq]; field_simp [hα]

private theorem goodBucketRound_meas_and_compl_le {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {f₀ : 𝒳 → ℝ} (hf₀ : Measurable f₀) (t : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let Tset := mvpModelFinset m g f₀ t ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m
    let L := Real.log (4 / (δ / (Tset.card : ℝ)))
    let good := ⋂ p ∈ Tset, {S : Fin n → 𝒳 × ℝ |
      |bucketQuantileError 𝒮 q p.1 p.2.2 (g p.2.1) -
          bucketQuantileError (empiricalScoreMeasure S) q p.1 p.2.2 (g p.2.1)| ≤
        3 * Real.sqrt (2 * L *
          𝒮.real (levelGroupSet p.1 p.2.2 (g p.2.1) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          2 * L / (n : ℝ)}
    MeasurableSet good ∧ (Measure.pi fun _ : Fin n ↦ 𝒮).real goodᶜ ≤ δ ∧
      (Measure.pi fun _ : Fin n ↦ 𝒮) goodᶜ ≤ ENNReal.ofReal δ := by
  intro Tset L good
  have hbounds := card_mvpModelFinset_triple_le hm g f₀ t
  have hN_ge1 : (1 : ℝ) ≤ (Tset.card : ℝ) := by exact_mod_cast hbounds.1
  have hδp_pos : 0 < δ / (Tset.card : ℝ) := div_pos hδ0 (by positivity)
  have hδp_le4 : δ / (Tset.card : ℝ) ≤ 4 :=
    (div_le_div₀ zero_le_one hδ1 zero_lt_one hN_ge1).trans (by norm_num)
  have hmeas : MeasurableSet good :=
    MeasurableSet.biInter (Finset.countable_toSet Tset) fun ⟨h, i, v⟩ hp ↦
      measurable_goodCell_bucketQuantileError 𝒮
        (measurable_of_mem_mvpModelFinset hg hf₀ t h (Finset.mem_product.mp hp).1) v (hg i) q _
  have hbad : (Measure.pi fun _ : Fin n ↦ 𝒮) goodᶜ ≤ ENNReal.ofReal δ :=
    prob_biInter_compl_le (Finset.card_pos.mp hbounds.1) fun ⟨h, i, v⟩ hp ↦
      measure_le_ofReal_of_real_le (bucketQuantileError_bernstein_compl_le 𝒮 (n := n)
        (measurable_of_mem_mvpModelFinset hg hf₀ t h (Finset.mem_product.mp hp).1)
        v (hg i) hq0 hq1 hδp_pos hδp_le4)
  exact ⟨hmeas, ENNReal.toReal_le_of_le_ofReal hδ0.le hbad, hbad⟩

end ReachableModelCount

/-! ### Theorem 4.1: Out-of-sample quantile multicalibration bound -/

section BatchMVPAlphaPrimeSection

/-- The $\ln$-corrected out-of-sample quantile multicalibration error bound $\alpha'$ from
Theorem 4.1 (`thm:BatchMVP_alpha_prime_bound`, `main.tex`, lines 664 and 1346). -/
noncomputable def batchMVPAlphaPrime (α ρ : ℝ) (d n T : ℕ) (δ : ℝ) : ℝ :=
  α + 21 * Real.sqrt (3 * ρ ^ 2 *
      (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
        (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (2 * α * (n : ℝ))) +
    12 * ρ ^ 2 * (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
      (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ))

/-- Unfolding identity for `batchMVPAlphaPrime`. -/
theorem batchMVPAlphaPrime_def (α ρ : ℝ) (d n T : ℕ) (δ : ℝ) :
    batchMVPAlphaPrime α ρ d n T δ =
      α + 21 * Real.sqrt (3 * ρ ^ 2 *
          (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
            (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (2 * α * (n : ℝ))) +
        12 * ρ ^ 2 * (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
          (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ)) := by rfl

/-- The literal printed formula for $\alpha'$ from `main.tex`, line 664, where `\ln` is omitted
in the second additive term. -/
noncomputable def batchMVPLiteralAlphaPrime (α ρ : ℝ) (d n T : ℕ) (δ : ℝ) : ℝ :=
  α + 21 * Real.sqrt (3 * ρ ^ 2 *
      (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
        (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (2 * α * (n : ℝ))) +
    12 * ρ ^ 2 * (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) +
      (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ))

/-- Unfolding identity for `batchMVPLiteralAlphaPrime`. -/
theorem batchMVPLiteralAlphaPrime_def (α ρ : ℝ) (d n T : ℕ) (δ : ℝ) :
    batchMVPLiteralAlphaPrime α ρ d n T δ =
      α + 21 * Real.sqrt (3 * ρ ^ 2 *
          (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
            (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (2 * α * (n : ℝ))) +
        12 * ρ ^ 2 * (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) +
          (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ)) := by rfl

/-- Since $\ln x \le x$ for all $x \ge 0$, the $\ln$-corrected tolerance `batchMVPAlphaPrime` is
always at most the literal printed formula `batchMVPLiteralAlphaPrime`. -/
theorem batchMVPAlphaPrime_le_literal {α ρ : ℝ} (hα : 0 ≤ α) {d n T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    batchMVPAlphaPrime α ρ d n T δ ≤ batchMVPLiteralAlphaPrime α ρ d n T δ := by
  rw [batchMVPAlphaPrime_def, batchMVPLiteralAlphaPrime_def]
  have hx : 0 ≤ 4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) := by positivity
  have hlog : Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) ≤
      4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) := by
    rcases hx.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
    · exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hmul_eq : ∀ x : ℝ,
      12 * ρ ^ 2 * x / (α * (n : ℝ)) = (12 * ρ ^ 2 / (α * (n : ℝ))) * x := fun x ↦ by ring
  have hmul : 12 * ρ ^ 2 * (Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
        (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ)) ≤
      12 * ρ ^ 2 * (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) +
        (T : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) / (α * (n : ℝ)) := by
    rw [hmul_eq, hmul_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) (by positivity)
  linarith

/-- Monotonicity of `batchMVPAlphaPrime` in the round count $T \ge 1$ whenever
$1 \le \rho^4 d / \alpha^2$ and $0 < \delta$. -/
theorem batchMVPAlphaPrime_mono_T {α ρ : ℝ} (hα : 0 < α) {d n : ℕ}
    (hd : 1 ≤ ρ ^ 4 * (d : ℝ) / α ^ 2) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {T₁ T₂ : ℕ} (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ T₂) :
    batchMVPAlphaPrime α ρ d n T₁ δ ≤ batchMVPAlphaPrime α ρ d n T₂ δ := by
  rw [batchMVPAlphaPrime_def, batchMVPAlphaPrime_def]
  have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_le : (T₁ : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr hT
  have hpi := Real.pi_pos
  have hlog1 : Real.log (4 * Real.pi ^ 2 * (T₁ : ℝ) ^ 2 / (3 * δ)) ≤
      Real.log (4 * Real.pi ^ 2 * (T₂ : ℝ) ^ 2 / (3 * δ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlog2_nn : 0 ≤ Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2) := Real.log_nonneg hd
  have hsum_le : Real.log (4 * Real.pi ^ 2 * (T₁ : ℝ) ^ 2 / (3 * δ)) +
        (T₁ : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2) ≤
      Real.log (4 * Real.pi ^ 2 * (T₂ : ℝ) ^ 2 / (3 * δ)) +
        (T₂ : ℝ) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2) := by gcongr
  gcongr

/-- Uniform high-probability good event for Theorem 4.1 (`thm:BatchMVP_alpha_prime_bound`): with
probability at least $1 - \delta$ over $S \sim \mathcal{S}^n$, every model
$h \in \mathcal{C}_T$ ($T \ge 1$) that is $\alpha$-approximately $q$-quantile multicalibrated on
$\tilde{\mathcal{S}}_S$ is `batchMVPAlphaPrime α ρ |ι| n T δ`-approximately $q$-quantile
multicalibrated on $\mathcal{S}$. -/
theorem batchMVP_alpha_prime_uniform_event {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Good : Set (Fin n → 𝒳 × ℝ),
      MeasurableSet Good ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real Good ∧
        ∀ S ∈ Good, ∀ T : ℕ, 1 ≤ T → ∀ h ∈ mvpModelFinset m g (mvpInitModel m f) T,
          IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g h →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n T δ) g h := by
  classical
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  by_cases hι : IsEmpty ι
  · refine ⟨Set.univ, MeasurableSet.univ, ?_,
      fun _ _ _ _ _ _ _ ↦ isApproxQuantileMulticalibrated_iff.mpr fun i ↦ hι.elim i⟩
    rw [probReal_univ]; linarith
  · have _ : Nonempty ι := not_isEmpty_iff.mp hι
    by_cases hδ1 : 1 ≤ δ
    · refine ⟨∅, MeasurableSet.empty, ?_, fun _ hS ↦ False.elim hS⟩; simp [Measure.real]; linarith
    · push Not at hδ1
      let f₀ : 𝒳 → ℝ := mvpInitModel m f
      have hf₀ : Measurable f₀ := measurable_mvpInitModel m hf
      have hf₀_grid : Set.range f₀ ⊆ (unitGrid m : Set ℝ) := by
        rintro _ ⟨x, rfl⟩; exact mvpInitModel_mem_unitGrid m f x
      let Tset (t : ℕ) := mvpModelFinset m g f₀ t ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m
      let δ_t (t : ℕ) : ℝ := 6 * δ / (Real.pi ^ 2 * (t : ℝ) ^ 2)
      let L_t (t : ℕ) : ℝ := Real.log (4 / (δ_t t / ((Tset t).card : ℝ)))
      let goodRound (k : ℕ) : Set (Fin n → 𝒳 × ℝ) := ⋂ p ∈ Tset (k + 1), {S |
        |bucketQuantileError 𝒮 q p.1 p.2.2 (g p.2.1) -
            bucketQuantileError (empiricalScoreMeasure S) q p.1 p.2.2 (g p.2.1)| ≤
          3 * Real.sqrt (2 * L_t (k + 1) *
            𝒮.real (levelGroupSet p.1 p.2.2 (g p.2.1) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
            2 * L_t (k + 1) / (n : ℝ)}
      let Good : Set (Fin n → 𝒳 × ℝ) := ⋂ k : ℕ, goodRound k
      have hδ_t_pos : ∀ {t : ℕ}, 1 ≤ t → 0 < δ_t t := fun {t} ht ↦ by
        have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
        have := Real.pi_pos; dsimp only [δ_t]; positivity
      have hδ_t_le1 : ∀ {t : ℕ}, 1 ≤ t → δ_t t ≤ 1 := fun {t} ht ↦ by
        dsimp only [δ_t]; have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast ht)
        rw [div_le_one (by positivity)]
        calc 6 * δ ≤ 6 * 1 := by gcongr
          _ ≤ Real.pi ^ 2 * (t : ℝ) ^ 2 := by nlinarith [six_lt_pi_sq]
      have hround := fun k : ℕ ↦ goodBucketRound_meas_and_compl_le 𝒮 (n := n) hm hq0 hq1 hg hf₀
        (k + 1) (hδ_t_pos (Nat.succ_pos k)) (hδ_t_le1 (Nat.succ_pos k))
      have hGood_meas : MeasurableSet Good := MeasurableSet.iInter fun k ↦ (hround k).1
      have hhasSum : HasSum (fun k : ℕ ↦ δ_t (k + 1)) δ := by
        have hmul := hasSum_zeta_two_shift.mul_left (6 * δ / Real.pi ^ 2)
        have heq_f : (fun k : ℕ ↦ (6 * δ / Real.pi ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
            fun k : ℕ ↦ δ_t (k + 1) := by ext k; dsimp [δ_t]; ring
        have heq_s : (6 * δ / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = δ := by
          field_simp [Real.pi_ne_zero]
        rwa [heq_f, heq_s] at hmul
      have hbad_le : Pn Goodᶜ ≤ ENNReal.ofReal δ := by
        rw [show Goodᶜ = ⋃ k : ℕ, (goodRound k)ᶜ by simp [Good]]
        calc Pn (⋃ k : ℕ, (goodRound k)ᶜ) ≤ ∑' k : ℕ, Pn (goodRound k)ᶜ := measure_iUnion_le _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ_t (k + 1)) := tsum_le_tsum fun k ↦ (hround k).2.2
          _ = ENNReal.ofReal (∑' k : ℕ, δ_t (k + 1)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hδ_t_pos (Nat.succ_pos k)).le)
                hhasSum.summable).symm
          _ = ENNReal.ofReal δ := by rw [hhasSum.tsum_eq]
      have hGood_prob : 1 - δ ≤ Pn.real Good := by
        have hbad_real : Pn.real Goodᶜ ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hbad_le
        rw [probReal_compl_eq hGood_meas] at hbad_real; linarith
      refine ⟨Good, hGood_meas, hGood_prob, fun S hS T hT h hh hcal ↦ ?_⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hT
      have hS_round : S ∈ goodRound k := (Set.mem_iInter.mp hS) k
      dsimp only [goodRound] at hS_round; rw [← hk] at hS_round
      have hh_grid := range_subset_unitGrid_of_mem_mvpModelFinset hf₀_grid T h hh
      have hh_meas := measurable_of_mem_mvpModelFinset hg hf₀ T h hh
      have hcb := card_mvpModelFinset_triple_le hm g f₀ T
      have hbase_ge4 : 4 ≤ 4 * m ^ 2 * Fintype.card ι := by
        have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
        have : 1 ≤ Fintype.card ι := Fintype.card_pos
        nlinarith
      have hbase_eq := mvp_base_eq (d := Fintype.card ι) hα.ne' hm_eq
      have hfirst_nn : 0 ≤ Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) := by
        refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
        have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT)
        calc 3 * δ ≤ 3 * 1 := by gcongr
          _ ≤ 4 * 6 * 1 := by norm_num
          _ ≤ 4 * Real.pi ^ 2 * (T : ℝ) ^ 2 := by gcongr; exact six_lt_pi_sq.le
      let B_T : ℝ := Real.log (4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
        (T : ℝ) * Real.log (ρ ^ 4 * (Fintype.card ι : ℝ) / α ^ 2)
      have hB_nn : 0 ≤ B_T := add_nonneg hfirst_nn (mul_nonneg (Nat.cast_nonneg T) (Real.log_nonneg
        (by rw [← hbase_eq]; exact_mod_cast (by omega : 1 ≤ 4 * m ^ 2 * Fintype.card ι))))
      have hL_le : L_t T ≤ 2 * B_T := by
        have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
        have hpi := Real.pi_pos
        have hN_pos : (0 : ℝ) < ((Tset T).card : ℝ) := Nat.cast_pos.mpr hcb.1
        have hN_le : ((Tset T).card : ℝ) ≤ (ρ ^ 4 * (Fintype.card ι : ℝ) / α ^ 2) ^ (2 * T) := by
          rw [← hbase_eq]
          exact_mod_cast hcb.2.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h4_eq : 4 / (δ_t T / ((Tset T).card : ℝ)) =
            (2 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) * ((Tset T).card : ℝ) := by
          dsimp only [δ_t]; field_simp [hδ.ne', hpi.ne', hT_pos.ne', hN_pos.ne']; ring
        have hlog1 := Real.log_le_log (by positivity : 0 < 2 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ))
          (by gcongr; norm_num : 2 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ) ≤
            4 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ))
        have hlog2 : Real.log ((Tset T).card : ℝ) ≤
            2 * ((T : ℝ) * Real.log (ρ ^ 4 * (Fintype.card ι : ℝ) / α ^ 2)) := by
          have h1 := Real.log_le_log hN_pos hN_le
          rw [Real.log_pow] at h1; push_cast at h1; linarith
        have hsplit : L_t T = Real.log (2 * Real.pi ^ 2 * (T : ℝ) ^ 2 / (3 * δ)) +
            Real.log ((Tset T).card : ℝ) := by
          dsimp only [L_t]; rw [h4_eq, Real.log_mul (by positivity) hN_pos.ne']
        dsimp only [B_T]; linarith
      have hN_ge1 : (1 : ℝ) ≤ ((Tset T).card : ℝ) := by exact_mod_cast hcb.1
      have hδp_pos : 0 < δ_t T / ((Tset T).card : ℝ) := div_pos (hδ_t_pos hT) (by positivity)
      have hL_nn : 0 ≤ L_t T := Real.log_nonneg ((one_le_div hδp_pos).mpr
        ((div_le_div₀ zero_le_one (hδ_t_le1 hT) zero_lt_one hN_ge1).trans (by norm_num)))
      rw [isApproxQuantileMulticalibrated_iff]; intro i
      rw [mul_quantileCalibError_eq_sum 𝒮 q h (hg i) hh_grid]
      have hemp_le :
          ∑ v ∈ unitGrid m, bucketQuantileError (empiricalScoreMeasure S) q h v (g i) ≤ α :=
        (mul_quantileCalibError_eq_sum (empiricalScoreMeasure S) q h (hg i) hh_grid) ▸
          isApproxQuantileMulticalibrated_iff.mp hcal i
      have hsum_step := Finset.sum_le_sum fun v (hv : v ∈ unitGrid m) ↦ by
        simp only [Set.mem_iInter] at hS_round
        have hS_cell : |bucketQuantileError 𝒮 q h v (g i) -
            bucketQuantileError (empiricalScoreMeasure S) q h v (g i)| ≤ _ :=
          hS_round (h, i, v)
            (Finset.mem_product.mpr ⟨hh, Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩⟩)
        exact show bucketQuantileError 𝒮 q h v (g i) ≤
            bucketQuantileError (empiricalScoreMeasure S) q h v (g i) +
              (3 * Real.sqrt (2 * L_t T *
                𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
                2 * L_t T / (n : ℝ)) by linarith [(abs_sub_le_iff.mp hS_cell).1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_step
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hlin_bound : ∑ _v ∈ unitGrid m, 2 * L_t T / (n : ℝ) ≤
          12 * ρ ^ 2 * B_T / (α * (n : ℝ)) := by
        rw [Finset.sum_const, card_unitGrid hm, nsmul_eq_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
        have h1 : ((m + 1 : ℕ) : ℝ) * (2 * L_t T / (n : ℝ)) ≤
            (2 * (m : ℝ)) * (2 * (2 * B_T) / (n : ℝ)) := by gcongr
        have h2 : (2 * (m : ℝ)) * (2 * (2 * B_T) / (n : ℝ)) = 4 * ρ ^ 2 * B_T / (α * (n : ℝ)) := by
          rw [hm_eq]; field_simp [hα.ne']; ring
        have hnn : 0 ≤ ρ ^ 2 * B_T / (α * (n : ℝ)) := by positivity
        linarith [show 4 * ρ ^ 2 * B_T / (α * (n : ℝ)) = 4 * (ρ ^ 2 * B_T / (α * (n : ℝ))) by ring,
          show 12 * ρ ^ 2 * B_T / (α * (n : ℝ)) = 12 * (ρ ^ 2 * B_T / (α * (n : ℝ))) by ring]
      have hsqrt_bound : ∑ v ∈ unitGrid m, 3 * Real.sqrt (2 * L_t T *
            𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) ≤
          21 * Real.sqrt (3 * ρ ^ 2 * B_T / (2 * α * (n : ℝ))) := by
        have hfactor : ∑ v ∈ unitGrid m, 3 * Real.sqrt (2 * L_t T *
              𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) =
            3 * Real.sqrt (2 * L_t T / (n : ℝ)) * ∑ v ∈ unitGrid m,
              Real.sqrt (𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [mul_div_right_comm, Real.sqrt_mul (by positivity), mul_assoc]
        rw [hfactor]
        have h1 := mul_le_mul_of_nonneg_left
          (sum_unitGrid_sqrt_le 𝒮 hm hh_meas (hg i)) (by positivity : 0 ≤ 3 * √(2 * L_t T / ↑n))
        have h2 : 3 * Real.sqrt (2 * L_t T / (n : ℝ)) * Real.sqrt (2 * (m : ℝ)) ≤
            3 * Real.sqrt (4 * ρ ^ 2 * B_T / (α * (n : ℝ))) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          calc (2 * L_t T / (n : ℝ)) * (2 * (m : ℝ))
              ≤ (2 * (2 * B_T) / (n : ℝ)) * (2 * (m : ℝ)) := by gcongr
            _ = 4 * ρ ^ 2 * B_T / (α * (n : ℝ)) := by
                rw [show 2 * (m : ℝ) = ρ ^ 2 / α by rw [hm_eq]; ring]; ring
        have h3 : 3 * Real.sqrt (4 * ρ ^ 2 * B_T / (α * (n : ℝ))) ≤
            21 * Real.sqrt (3 * ρ ^ 2 * B_T / (2 * α * (n : ℝ))) := by
          conv_lhs =>
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (by positivity)]
          conv_rhs =>
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21), ← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have hnn : 0 ≤ ρ ^ 2 * B_T / (α * (n : ℝ)) := by positivity
          linarith [show 3 ^ 2 * (4 * ρ ^ 2 * B_T / (α * (n : ℝ))) =
              36 * (ρ ^ 2 * B_T / (α * (n : ℝ))) by ring,
            show 21 ^ 2 * (3 * ρ ^ 2 * B_T / (2 * α * (n : ℝ))) =
              (1323 / 2) * (ρ ^ 2 * B_T / (α * (n : ℝ))) by ring]
        exact h1.trans (h2.trans h3)
      rw [batchMVPAlphaPrime_def]; dsimp only [B_T] at hlin_bound hsqrt_bound; linarith

/-- Uniform stopping-time version of Theorem 4.1 (`main.tex`, line 656): holds for any
data-dependent stopping round $T(S) \ge 1$. -/
theorem batchMVP_alpha_prime_stopping_bound {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (T : (Fin n → 𝒳 × ℝ) → ℕ) (hT : ∀ S, 1 ≤ T S) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S)) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T S) δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S))} := by
  obtain ⟨Good, _, hGood_prob, hGood_spec⟩ :=
    batchMVP_alpha_prime_uniform_event 𝒮 (n := n) hm hq0 hq1 hα hm_eq hg hf hδ
  exact hGood_prob.trans (measureReal_mono_any fun S hS hcal ↦
    hGood_spec S hS (T S) (hT S) _ (batchMVPRun_mem_mvpModelFinset _ m q α g f (T S)) hcal)

/-- Theorem 4.1 (`thm:BatchMVP_alpha_prime_bound`, `main.tex`, lines 660--666, $\ln$-corrected):
for any fixed round count $T \ge 1$ and $m = \rho^2 / (2\alpha)$, with probability at least
$1 - \delta$ over $S \sim \mathcal{S}^n$, if `batchMVPRun` is $\alpha$-approximately $q$-quantile
multicalibrated on $\tilde{\mathcal{S}}_S$, then it is
`batchMVPAlphaPrime α ρ |ι| n T δ`-approximately $q$-quantile multicalibrated on $\mathcal{S}$.
-/
theorem batchMVP_alpha_prime_bound {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n T δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T)} :=
  batchMVP_alpha_prime_stopping_bound 𝒮 hm hq0 hq1 hα hm_eq hg hf hδ (fun _ ↦ T) (fun _ ↦ hT)

/-- Stopping-time version of Theorem 4.1 for the literal printed tolerance
`batchMVPLiteralAlphaPrime` ($T(S) \ge 1$). -/
theorem batchMVP_literal_alpha_prime_stopping_bound {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (T : (Fin n → 𝒳 × ℝ) → ℕ) (hT : ∀ S, 1 ≤ T S) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S)) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPLiteralAlphaPrime α ρ (Fintype.card ι) n (T S) δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S))} :=
  (batchMVP_alpha_prime_stopping_bound 𝒮 hm hq0 hq1 hα hm_eq hg hf hδ T hT).trans
    (measureReal_mono_any fun _ hS hcal ↦
      isApproxQuantileMulticalibrated_mono (batchMVPAlphaPrime_le_literal hα.le hδ.le) (hS hcal))

/-- Theorem 4.1 (`thm:BatchMVP_alpha_prime_bound`, `main.tex`, line 664, literal printed $\alpha'$):
fixed round count $T \ge 1$. -/
theorem batchMVP_literal_alpha_prime_bound {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPLiteralAlphaPrime α ρ (Fintype.card ι) n T δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T)} :=
  batchMVP_literal_alpha_prime_stopping_bound 𝒮 hm hq0 hq1 hα hm_eq hg hf hδ (fun _ ↦ T)
    (fun _ ↦ hT)

/-- Stopping-time $(T(S) + 1)$-indexed variant of Theorem 4.1 covering arbitrary stopping times
$T : (\mathrm{Fin}\,n \to \mathcal{X} \times \mathbb{R}) \to \mathbb{N}$ (including $T(S) = 0$).
-/
theorem batchMVP_alpha_prime_stopping_bound_all_rounds {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (T : (Fin n → 𝒳 × ℝ) → ℕ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S)) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T S + 1) δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f (T S))} := by
  obtain ⟨Good, _, hGood_prob, hGood_spec⟩ :=
    batchMVP_alpha_prime_uniform_event 𝒮 (n := n) hm hq0 hq1 hα hm_eq hg hf hδ
  exact hGood_prob.trans (measureReal_mono_any fun S hS hcal ↦
    hGood_spec S hS (T S + 1) (Nat.succ_pos (T S)) _
      (mvpModelFinset_subset_succ m g (mvpInitModel m f) (T S)
        (batchMVPRun_mem_mvpModelFinset _ m q α g f (T S))) hcal)

/-- $(T + 1)$-indexed variant of Theorem 4.1 covering all $T \in \mathbb{N}$ including $T = 0$,
corresponding to union-bounding with $\delta_t = 6\delta / (\pi^2 (t + 1)^2)$. -/
theorem batchMVP_alpha_prime_bound_all_rounds {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    [Nonempty ι] (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T) →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T + 1) δ) g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T)} :=
  batchMVP_alpha_prime_stopping_bound_all_rounds 𝒮 hm hq0 hq1 hα hm_eq hg hf hδ (fun _ ↦ T)

/-- Stopping-time conformal prediction-set coverage corollary of Theorem 4.1 via
`approxQuantileMulticalibrated_predictionSet_bound` ($T(S) \ge 1$). -/
theorem batchMVP_alpha_prime_stopping_predictionSet_bound
    {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) (T : (Fin n → 𝒳 × ℝ) → ℕ) (hT : ∀ S, 1 ≤ T S) :
    let 𝒮 := μ𝒳 ⊗ₘ scoreKernel κ𝒴 s
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      {D : Fin n → 𝒳 × 𝒴 |
        let fT := batchMVPRun (empiricalScoreMeasure (scoreSample s D)) m q α g f
          (T (scoreSample s D))
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure (scoreSample s D)) q α g fT →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T (scoreSample s D)) δ) g fT ∧
          ∀ (i : ι) (v : ℝ),
            0 < 𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ) →
            |((μ𝒳 ⊗ₘ κ𝒴)[|levelGroupSet fT v (g i) ×ˢ Set.univ]).real
                {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s fT z.1} - q| ≤
              Real.sqrt (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T (scoreSample s D)) δ) /
                Real.sqrt (𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ))} := by
  intro 𝒮
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  obtain ⟨Good, hGood_meas, hGood_prob, hGood_spec⟩ :=
    batchMVP_alpha_prime_uniform_event 𝒮 (n := n) hm hq0 hq1 hα hm_eq hg hf hδ
  have hpre_prob : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      ((scoreSample s) ⁻¹' Good) := by
    rw [Measure.real, ← Measure.map_apply (measurable_scoreSample hs) hGood_meas,
      map_scoreSample_pi μ𝒳 κ𝒴 hs n]
    exact hGood_prob
  refine hpre_prob.trans (measureReal_mono_any fun D hD hcal ↦ ?_)
  have hfT_cal := hGood_spec (scoreSample s D) hD (T (scoreSample s D)) (hT (scoreSample s D)) _
    (batchMVPRun_mem_mvpModelFinset _ m q α g f _) hcal
  exact ⟨hfT_cal, fun i v hpos ↦ approxQuantileMulticalibrated_predictionSet_bound μ𝒳 κ𝒴 hs hg
    (measurable_batchMVPRun _ m q α hg hf _)
    ((unitGrid m).finite_toSet.subset (batchMVPRun_range_subset_unitGrid _ m q α g f _))
    hfT_cal i v hpos⟩

/-- Out-of-sample conformal prediction-set coverage corollary of Theorem 4.1 via
`approxQuantileMulticalibrated_predictionSet_bound` ($T \ge 1$). -/
theorem batchMVP_alpha_prime_predictionSet_bound
    {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {q α ρ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : 1 ≤ T) :
    let 𝒮 := μ𝒳 ⊗ₘ scoreKernel κ𝒴 s
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      {D : Fin n → 𝒳 × 𝒴 |
        let fT := batchMVPRun (empiricalScoreMeasure (scoreSample s D)) m q α g f T
        IsApproxQuantileMulticalibrated (empiricalScoreMeasure (scoreSample s D)) q α g fT →
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n T δ) g fT ∧
          ∀ (i : ι) (v : ℝ),
            0 < 𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ) →
            |((μ𝒳 ⊗ₘ κ𝒴)[|levelGroupSet fT v (g i) ×ˢ Set.univ]).real
                {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s fT z.1} - q| ≤
              Real.sqrt (batchMVPAlphaPrime α ρ (Fintype.card ι) n T δ) /
                Real.sqrt (𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ))} :=
  batchMVP_alpha_prime_stopping_predictionSet_bound μ𝒳 κ𝒴 hs hm hq0 hq1 hα hm_eq hg hf hδ
    (fun _ ↦ T) (fun _ ↦ hT)

end BatchMVPAlphaPrimeSection

end Papers.arxiv_2209_15145

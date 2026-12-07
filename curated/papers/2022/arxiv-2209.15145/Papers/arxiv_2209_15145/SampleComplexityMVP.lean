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

public import Papers.arxiv_2209_15145.GeneralizationMVP

/-!
# Sample Complexity and End-to-End PAC Guarantees for `BatchMVP`

This module formalizes the finite-sample halting complexity bound of `BatchMVP` with
$m = \rho^2 / (2\alpha)$ and its end-to-end PAC conformal prediction-set corollary from *Batch
Multivalid Conformal Prediction* (`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.batchMVPSampleBound`,
  `Papers.arxiv_2209_15145.batchMVPSampleBound_def`: sample complexity lower bound
  $92928 (\ln(128\rho^3 / (\alpha^2 \delta)) + (8\rho^3 / \alpha^2) \ln(\rho^4 |\mathcal{G}| /
  \alpha^2)) \max(\rho^4 / (4\alpha^4), \rho^6 / \alpha^4)$.
* `Papers.arxiv_2209_15145.batchMVP_sample_complexity`: high-probability ($1 - \delta$) halting
  within $T \le 8\rho^3 / \alpha^2$ rounds at an empirically $\alpha$-approximately $q$-quantile
  multicalibrated predictor.
* `Papers.arxiv_2209_15145.batchMVP_sample_complexity_predictionSet`: end-to-end PAC
  out-of-sample quantile multicalibration and conditional conformal prediction-set coverage
  guarantee combining `batchMVP_sample_complexity` and `batchMVP_alpha_prime_uniform_event`.

## Source correspondence

* `BatchMVP` sample complexity (`thm:BatchMVP_sample_complexity`,
  `main.tex`, lines 670--677 and 1385--1520):
  `batchMVPSampleBound`, `batchMVPSampleBound_def`, `batchMVP_sample_complexity`,
  `batchMVP_sample_complexity_predictionSet`.

## Formalization Notes

* In `thm:BatchMVP_sample_complexity` (`main.tex`, line 673 inside `\iffull`), $\delta'$ is a typo
  for $\delta$; moreover, `main.tex`, lines 1456 and 1500 evaluate $\frac{\rho}{8m^2} -
  \frac{\alpha}{8m\rho}$ as $-\frac{\alpha^2}{4\rho^3}$ instead of $0$ when
  $m = \frac{\rho^2}{2\alpha}$. Here we use the sharp $\frac{2}{3} \cdot \frac{\alpha}{m}$
  bucket-error lower bound when $m \ge 2$ and direct $[0, 1]$-endpoint pinball comparison when
  $m = 1$ to obtain $-\frac{\alpha^2}{8\rho^3}$ per round under the exact printed sample
  complexity `batchMVPSampleBound`.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-! ### Private probability, measurability, and grid helpers -/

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

private theorem probReal_inter_ge_of_compl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {δ₁ δ₂ : ℝ}
    (hpA : 1 - δ₁ ≤ P.real A) (hpB : 1 - δ₂ ≤ P.real B) :
    1 - (δ₁ + δ₂) ≤ P.real (A ∩ B) := by
  have hu : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [Set.compl_inter, Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) (measure_union_le _ _)
  rw [probReal_compl_eq (hA.inter hB), probReal_compl_eq hA, probReal_compl_eq hB] at hu
  linarith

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

private theorem bucketQuantileError_le_prob {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsFiniteMeasure 𝒮] (q : ℝ) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (f : 𝒳 → ℝ) (v : ℝ) (G : Set 𝒳) :
    bucketQuantileError 𝒮 q f v G ≤ 𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) := by
  rw [bucketQuantileError_def]
  have hcond : (𝒮[|levelGroupSet f v G ×ˢ Set.univ]).real {p | p.2 ≤ f p.1} ∈
      Set.Icc (0 : ℝ) 1 := by
    by_cases h0 : 𝒮 (levelGroupSet f v G ×ˢ Set.univ) = 0
    · rw [cond_eq_zero_of_meas_eq_zero h0]; simp [Measure.real]
    · let _ : IsProbabilityMeasure (𝒮[|levelGroupSet f v G ×ˢ Set.univ]) :=
        cond_isProbabilityMeasure h0
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact mul_le_of_le_one_right measureReal_nonneg (by nlinarith [hcond.1, hcond.2])

private theorem multicalibrated_of_one_lt_alpha {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮]
    {m : ℕ} {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα1 : 1 < α)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {ft : 𝒳 → ℝ} (hft_meas : Measurable ft) (hft_grid : Set.range ft ⊆ (unitGrid m : Set ℝ)) :
    IsApproxQuantileMulticalibrated 𝒮 q α g ft := by
  rw [isApproxQuantileMulticalibrated_iff]; intro i
  rw [mul_quantileCalibError_eq_sum 𝒮 q ft (hg i) hft_grid]
  exact ((Finset.sum_le_sum fun v _ ↦ bucketQuantileError_le_prob 𝒮 q hq0 hq1 ft v (g i)).trans
    (sum_unitGrid_bucket_mass_le_one 𝒮 hft_meas (hg i))).trans hα1.le

private theorem cond_shiftedScoreCDF_eq_const {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) {ft : 𝒳 → ℝ} (hft : Measurable ft) {v : ℝ} {G : Set 𝒳}
    (hG : MeasurableSet G) (τ : ℝ) :
    (𝒮[|levelGroupSet ft v G ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + τ} =
      (𝒮[|levelGroupSet ft v G ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ v + τ} := by
  have hBu : MeasurableSet (levelGroupSet ft v G ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_levelGroupSet hft v hG).prod MeasurableSet.univ
  have hinter : (levelGroupSet ft v G ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + τ} =
      (levelGroupSet ft v G ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ v + τ} := by
    ext ⟨x, s⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by rw [(mem_levelGroupSet_iff.mp hx).1]
  simp only [Measure.real, ProbabilityTheory.cond_apply hBu, hinter]

private theorem mvpInitModel_mem_mvpModelFinset {𝒳 ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) :
    ∀ t : ℕ, f₀ ∈ mvpModelFinset m g f₀ t
  | 0 => by simp
  | t + 1 => mvpModelFinset_subset_succ m g f₀ t (mvpInitModel_mem_mvpModelFinset m g f₀ t)

private theorem mvpModelFinset_mono {𝒳 ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → Set 𝒳) (f₀ : 𝒳 → ℝ) {a b : ℕ} (hab : a ≤ b) :
    mvpModelFinset m g f₀ a ⊆ mvpModelFinset m g f₀ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact (ih (Nat.le_add_right a d)).trans (mvpModelFinset_subset_succ m g f₀ (a + d))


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


end InternalHelpers

/-! ### Theorem 4.2: Finite-sample halting complexity of `BatchMVP` -/

section BatchMVPSampleComplexitySection

/-- Sample complexity lower bound from Theorem 4.2 (`thm:BatchMVP_sample_complexity`, `main.tex`,
lines 673--675) ensuring that `BatchMVP` with $m = \rho^2 / (2\alpha)$ halts within
$T \le 8\rho^3 / \alpha^2$ rounds with probability at least $1 - \delta$. -/
noncomputable def batchMVPSampleBound (α ρ : ℝ) (d : ℕ) (δ : ℝ) : ℝ :=
  92928 * (Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) +
      8 * ρ ^ 3 / α ^ 2 * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) *
    max (ρ ^ 4 / (4 * α ^ 4)) (ρ ^ 6 / α ^ 4)

/-- Unfolding identity for `batchMVPSampleBound`. -/
theorem batchMVPSampleBound_def (α ρ : ℝ) (d : ℕ) (δ : ℝ) :
    batchMVPSampleBound α ρ d δ =
      92928 * (Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) +
          8 * ρ ^ 3 / α ^ 2 * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) *
        max (ρ ^ 4 / (4 * α ^ 4)) (ρ ^ 6 / α ^ 4) := by rfl

private theorem unitGrid_one_mem_cases {v : ℝ} (hv : v ∈ unitGrid 1) : v = 0 ∨ v = 1 := by
  rw [unitGrid_def, Finset.mem_image] at hv
  rcases hv with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
  interval_cases k <;> [exact Or.inl (by simp); exact Or.inr (by simp)]

private theorem cond_compProd_le_zero_and_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {B : Set 𝒳} (hB : MeasurableSet B) (hμ0 : μ𝒳 B ≠ 0) :
    ((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ (0 : ℝ)} = 0 ∧
      ((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ (1 : ℝ)} = 1 := by
  let _ : IsProbabilityMeasure (μ𝒳[|B]) := cond_isProbabilityMeasure hμ0
  rw [cond_compProd_univ_eq μ𝒳 κ𝒮 hB]
  have hsupp := supp_Icc_compProd (μ𝒳[|B]) hcont
  have hnull0 := nullSingleton_fiber_compProd (μ𝒳[|B]) hcont
    (g := fun _ ↦ (0 : ℝ)) measurable_const
  have h0 : ((μ𝒳[|B]) ⊗ₘ κ𝒮) {p : 𝒳 × ℝ | p.2 ≤ (0 : ℝ)} = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hsupp hnull0)
    by_cases hs0 : p.2 = 0
    · exact Or.inr hs0
    · exact Or.inl (Set.mem_prod.mpr ⟨trivial, fun hm ↦ hs0 (le_antisymm hp hm.1)⟩)
  have hc1 : ((μ𝒳[|B]) ⊗ₘ κ𝒮) {p : 𝒳 × ℝ | p.2 ≤ (1 : ℝ)}ᶜ = 0 :=
    measure_mono_null (fun _ hp ↦ Set.mem_prod.mpr ⟨trivial, fun hm ↦ hp hm.2⟩) hsupp
  have h1 := (prob_compl_eq_zero_iff (s := {p : 𝒳 × ℝ | p.2 ≤ (1 : ℝ)})
    (measurableSet_le measurable_snd measurable_const)).mp hc1
  exact ⟨by simp [Measure.real, h0], by simp [Measure.real, h1]⟩

private theorem bucketQuantileError_unitGrid_one_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {q : ℝ} {f : 𝒳 → ℝ} (hf : Measurable f) {G : Set 𝒳} (hG : MeasurableSet G) :
    bucketQuantileError (μ𝒳 ⊗ₘ κ𝒮) q f 0 G =
        (μ𝒳 ⊗ₘ κ𝒮).real (levelGroupSet f 0 G ×ˢ (Set.univ : Set ℝ)) * q ^ 2 ∧
      bucketQuantileError (μ𝒳 ⊗ₘ κ𝒮) q f 1 G =
        (μ𝒳 ⊗ₘ κ𝒮).real (levelGroupSet f 1 G ×ˢ (Set.univ : Set ℝ)) * (1 - q) ^ 2 := by
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have haux : ∀ (v r : ℝ),
      (∀ B : Set 𝒳, MeasurableSet B → μ𝒳 B ≠ 0 →
        (𝒮[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ v} = r) →
      bucketQuantileError 𝒮 q f v G =
        𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) * (q - r) ^ 2 := by
    intro v r hr; let B := levelGroupSet f v G
    have hB : MeasurableSet B := measurableSet_levelGroupSet hf v hG
    rw [bucketQuantileError_def]
    by_cases h0 : 𝒮 (B ×ˢ Set.univ) = 0
    · rw [Measure.real, h0, ENNReal.toReal_zero, zero_mul, zero_mul]
    · have hμ0 : μ𝒳 B ≠ 0 := by rwa [← compProd_prod_univ μ𝒳 κ𝒮 hB]
      have hcond := cond_shiftedScoreCDF_eq_const 𝒮 hf (v := v) hG 0
      simp only [add_zero] at hcond; rw [hcond, hr B hB hμ0]
  refine ⟨?_, ?_⟩
  · simpa using haux 0 0 fun B hB hμ0 ↦ (cond_compProd_le_zero_and_one μ𝒳 κ𝒮 hcont hB hμ0).1
  · rw [show (1 - q) ^ 2 = (q - 1) ^ 2 by ring]
    exact haux 1 1 fun B hB hμ0 ↦ (cond_compProd_le_zero_and_one μ𝒳 κ𝒮 hcont hB hμ0).2

private theorem log_div_mul_card_le {d K₁ : ℕ} {α ρ δ c : ℝ}
    (hρ1 : 1 ≤ ρ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hc0 : 0 < c) (hc8 : c ≤ 8) (hK₁ : (K₁ : ℝ) + 1 ≤ (9 / 8) * (8 * ρ ^ 3 / α ^ 2))
    {N : ℕ} (hN1 : 1 ≤ N) (hN_le : (N : ℝ) ≤ (ρ ^ 4 * (d : ℝ) / α ^ 2) ^ (K₁ + 1))
    (hbase1 : 1 ≤ ρ ^ 4 * (d : ℝ) / α ^ 2) :
    Real.log (c / δ * (N : ℝ)) ≤
      (9 / 8) * (Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) +
        8 * ρ ^ 3 / α ^ 2 * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hρ3 : 1 ≤ ρ ^ 3 := one_le_pow₀ hρ1
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have hsplit : Real.log (c / δ * (N : ℝ)) = Real.log (c / δ) + Real.log (N : ℝ) :=
    Real.log_mul (by positivity) hN_pos.ne'
  have hfirst : Real.log (c / δ) ≤ Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) := by
    refine Real.log_le_log (by positivity) ((div_le_div_iff₀ hδ0 (by positivity)).mpr ?_)
    calc c * (α ^ 2 * δ) ≤ 8 * (1 * δ) := by gcongr
      _ = 8 * δ := by ring
      _ ≤ 128 * ρ ^ 3 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have hfirst_nn : 0 ≤ Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) := by
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    calc α ^ 2 * δ ≤ 1 * 1 := mul_le_mul hα2 hδ1 hδ0.le zero_le_one
      _ ≤ 128 * ρ ^ 3 := by linarith
  have hsecond : Real.log (N : ℝ) ≤
      ((9 / 8) * (8 * ρ ^ 3 / α ^ 2)) * Real.log (ρ ^ 4 * (d : ℝ) / α ^ 2) := by
    have h1 := Real.log_le_log hN_pos hN_le; rw [Real.log_pow] at h1; push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hK₁ (Real.log_nonneg hbase1))
  linarith

private theorem batchMVP_good_sample_event {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hρ1 : 1 ≤ ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn : batchMVPSampleBound α ρ (Fintype.card ι) δ ≤ (n : ℝ)) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    let K₁ : ℕ := Nat.floor (8 * ρ ^ 3 / α ^ 2)
    ∃ Good : Set (Fin n → 𝒳 × ℝ),
      MeasurableSet Good ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real Good ∧
        (∀ S ∈ Good, ∀ k : Fin n, (S k).2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ S ∈ Good, ∀ h ∈ mvpModelFinset m g (mvpInitModel m f) K₁, ∀ i : ι,
          ∀ v ∈ unitGrid m,
          |bucketQuantileError 𝒮 q h v (g i) -
              bucketQuantileError (empiricalScoreMeasure S) q h v (g i)| ≤
            α / (60 * (m : ℝ))) ∧
        (∀ S ∈ Good, ∀ h ∈ mvpModelFinset m g (mvpInitModel m f) (K₁ + 1),
          |pinballRisk (empiricalScoreMeasure S) q h - pinballRisk 𝒮 q h| ≤
            (3 / 1216) * (α ^ 2 / ρ ^ 3)) := by
  classical
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  let f₀ : 𝒳 → ℝ := mvpInitModel m f
  have hf₀ : Measurable f₀ := measurable_mvpInitModel m hf
  have hf₀_grid : Set.range f₀ ⊆ (unitGrid m : Set ℝ) := by
    rintro _ ⟨x, rfl⟩; exact mvpInitModel_mem_unitGrid m f x
  let K₁ : ℕ := Nat.floor (8 * ρ ^ 3 / α ^ 2)
  let U₁ := mvpModelFinset m g f₀ K₁ ×ˢ (Finset.univ : Finset ι) ×ˢ unitGrid m
  let U₂ := mvpModelFinset m g f₀ (K₁ + 1)
  have hU₁_bounds := card_mvpModelFinset_triple_le hm g f₀ K₁
  have hU₂_ne : U₂.Nonempty := ⟨f₀, mvpInitModel_mem_mvpModelFinset m g f₀ (K₁ + 1)⟩
  have hU₂_ge1 : 1 ≤ U₂.card := hU₂_ne.card_pos
  let L₁ : ℝ := Real.log (4 / (δ / 2 / (U₁.card : ℝ)))
  let L₂ : ℝ := Real.log (2 / (δ / (2 * (U₂.card : ℝ))))
  let Good₀ : Set (Fin n → 𝒳 × ℝ) :=
    Set.univ.pi fun _ : Fin n ↦ (Set.univ : Set 𝒳) ×ˢ Set.Icc 0 1
  let Good₁ : Set (Fin n → 𝒳 × ℝ) := ⋂ p ∈ U₁, {S |
    |bucketQuantileError 𝒮 q p.1 p.2.2 (g p.2.1) -
        bucketQuantileError (empiricalScoreMeasure S) q p.1 p.2.2 (g p.2.1)| ≤
      3 * Real.sqrt (2 * L₁ *
        𝒮.real (levelGroupSet p.1 p.2.2 (g p.2.1) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
        2 * L₁ / (n : ℝ)}
  let Good₂ : Set (Fin n → 𝒳 × ℝ) := ⋂ h ∈ U₂, {S |
    |((n : ℝ))⁻¹ * (∑ k : Fin n, ProbabilityTheory.pinballLoss q (S k).2 (h (S k).1)) -
        ∫ p, ProbabilityTheory.pinballLoss q p.2 (h p.1) ∂𝒮| ≤
          (1 - 0) * Real.sqrt (L₂ / (2 * (n : ℝ)))}
  let Good := Good₀ ∩ (Good₁ ∩ Good₂)
  have hGood₀_meas : MeasurableSet Good₀ :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ.prod measurableSet_Icc
  have hG₁ := goodBucketRound_meas_and_compl_le 𝒮 (n := n) hm hq0 hq1 hg hf₀ K₁
    (half_pos hδ0) (by linarith)
  have hGood₂_meas : MeasurableSet Good₂ :=
    MeasurableSet.biInter (Finset.countable_toSet U₂) fun h hh ↦
      measurableSet_le (continuous_abs.measurable.comp ((measurable_const.mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pinballLoss_pair q).comp
          (((measurable_of_mem_mvpModelFinset hg hf₀ (K₁ + 1) h hh).comp
            measurable_fst).prodMk measurable_snd)).comp (measurable_pi_apply k))).sub
        measurable_const)) measurable_const
  have hGood_meas : MeasurableSet Good := hGood₀_meas.inter (hG₁.1.inter hGood₂_meas)
  have hGood₀_prob : Pn Good₀ᶜ = 0 := (prob_compl_eq_zero_iff hGood₀_meas).mpr (by
    have hc : 𝒮 ((Set.univ : Set 𝒳) ×ˢ Set.Icc (0 : ℝ) 1) = 1 :=
      (prob_compl_eq_zero_iff (MeasurableSet.univ.prod measurableSet_Icc)).mp (by
        rw [show ((Set.univ : Set 𝒳) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ =
          Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ by ext ⟨x, s⟩; simp]
        exact supp_Icc_compProd μ𝒳 hcont)
    simp [Good₀, Pn, Measure.pi_pi, hc])
  have hδ₂_pos : 0 < δ / (2 * (U₂.card : ℝ)) := by positivity
  have hδ₂_le2 : δ / (2 * (U₂.card : ℝ)) ≤ 2 := by
    have hU₂ : (1 : ℝ) ≤ (U₂.card : ℝ) := by exact_mod_cast hU₂_ge1
    calc δ / (2 * (U₂.card : ℝ)) ≤ 1 / (2 * 1) :=
          div_le_div₀ zero_le_one hδ1.le (by norm_num) (by linarith)
      _ ≤ 2 := by norm_num
  have hGood₂_bad : Pn Good₂ᶜ ≤ ENNReal.ofReal (δ / 2) := by
    have hsupp_ae : ∀ᵐ p ∂𝒮, p.2 ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr
      (measure_mono_null (fun _ hp ↦ Set.mem_prod.mpr ⟨trivial, hp⟩) (supp_Icc_compProd μ𝒳 hcont))
    refine prob_biInter_compl_le hU₂_ne fun h hh ↦ ?_
    have hh_meas := measurable_of_mem_mvpModelFinset hg hf₀ (K₁ + 1) h hh
    have hh_grid := range_subset_unitGrid_of_mem_mvpModelFinset hf₀_grid (K₁ + 1) h hh
    have hloss_mem :
        ∀ᵐ p ∂𝒮, ProbabilityTheory.pinballLoss q p.2 (h p.1) ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hsupp_ae] with p hp
      have hhp := mem_Icc_of_mem_unitGrid (hh_grid ⟨p.1, rfl⟩)
      exact ⟨ProbabilityTheory.pinballLoss_nonneg ⟨hq0, hq1⟩ _ _,
        pinballLoss_le_one hq0 hq1 hhp.1 hhp.2 hp.1 hp.2⟩
    rw [show (δ / 2) / (U₂.card : ℝ) = δ / (2 * (U₂.card : ℝ)) by ring]
    exact measure_le_ofReal_of_real_le (empirical_mean_hoeffding_compl_le 𝒮 (n := n)
      ((measurable_pinballLoss_pair q).comp ((hh_meas.comp measurable_fst).prodMk measurable_snd))
      zero_le_one hloss_mem hδ₂_pos hδ₂_le2)
  have hGood_prob : 1 - δ ≤ Pn.real Good := by
    have hsub : Goodᶜ ⊆ Good₀ᶜ ∪ (Good₁ᶜ ∪ Good₂ᶜ) := fun S hS ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hS ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hGood_bad : Pn Goodᶜ ≤ ENNReal.ofReal δ := calc
      Pn Goodᶜ ≤ Pn (Good₀ᶜ ∪ (Good₁ᶜ ∪ Good₂ᶜ)) := measure_mono hsub
      _ ≤ Pn Good₀ᶜ + (Pn Good₁ᶜ + Pn Good₂ᶜ) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ 0 + (ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2)) := by
          rw [hGood₀_prob]; exact add_le_add le_rfl (add_le_add hG₁.2.2 hGood₂_bad)
      _ = ENNReal.ofReal δ := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hbad_real : Pn.real Goodᶜ ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0.le hGood_bad
    rw [probReal_compl_eq hGood_meas] at hbad_real; linarith
  have hbase_eq := mvp_base_eq (d := Fintype.card ι) hα0.ne' hm_eq
  have hbase1 : 1 ≤ ρ ^ 4 * (Fintype.card ι : ℝ) / α ^ 2 := by
    have : 1 ≤ 4 * m ^ 2 * Fintype.card ι :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) Fintype.card_pos
    rw [← hbase_eq]; exact_mod_cast this
  have hK₁_ge8 : 8 ≤ K₁ := Nat.le_floor (by
    have hρ3 : 1 ≤ ρ ^ 3 := one_le_pow₀ hρ1
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]; nlinarith)
  have hK₁_succ : (K₁ : ℝ) + 1 ≤ (9 / 8) * (8 * ρ ^ 3 / α ^ 2) := by
    have := Nat.floor_le (by positivity : 0 ≤ 8 * ρ ^ 3 / α ^ 2)
    have : (8 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge8
    linarith
  let L_n : ℝ := Real.log (128 * ρ ^ 3 / (α ^ 2 * δ)) +
    8 * ρ ^ 3 / α ^ 2 * Real.log (ρ ^ 4 * (Fintype.card ι : ℝ) / α ^ 2)
  have hL₁_le : L₁ ≤ (9 / 8) * L_n := by
    have hU₁_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU₁_bounds.1
    rw [show L₁ = Real.log (8 / δ * (U₁.card : ℝ)) by
      dsimp only [L₁]; congr 1; field_simp [hδ0.ne', hU₁_pos.ne']; ring]
    exact log_div_mul_card_le hρ1 hα0 hα1 hδ0 hδ1.le (by norm_num) (by norm_num) hK₁_succ
      hU₁_bounds.1 (by rw [← hbase_eq]; exact_mod_cast hU₁_bounds.2) hbase1
  have hL₂_le : L₂ ≤ (9 / 8) * L_n := by
    have hU₂_pos : (0 : ℝ) < (U₂.card : ℝ) := Nat.cast_pos.mpr hU₂_ge1
    rw [show L₂ = Real.log (4 / δ * (U₂.card : ℝ)) by
      dsimp only [L₂]; congr 1; field_simp [hδ0.ne', hU₂_pos.ne']; ring]
    exact log_div_mul_card_le hρ1 hα0 hα1 hδ0 hδ1.le (by norm_num) (by norm_num) hK₁_succ
      hU₂_ge1 (by
        rw [← hbase_eq]
        exact_mod_cast (card_mvpModelFinset_le_four_mul hm g f₀ (K₁ + 1)))
      hbase1
  rw [batchMVPSampleBound_def] at hn
  have hL₁_nn : 0 ≤ L₁ := by
    have hU₁ : (1 : ℝ) ≤ (U₁.card : ℝ) := by exact_mod_cast hU₁_bounds.1
    exact Real.log_nonneg ((one_le_div (div_pos (half_pos hδ0) (by positivity))).mpr
      ((div_le_div₀ zero_le_one (by linarith) zero_lt_one hU₁).trans (by norm_num)))
  have hL_n_nn : 0 ≤ L_n := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL_n_div_m : L_n / (n : ℝ) ≤ α ^ 2 / (92928 * (m : ℝ) ^ 2) := by
    have hn_m : 92928 * L_n * ((m : ℝ) ^ 2 / α ^ 2) ≤ (n : ℝ) := by
      rw [show (m : ℝ) ^ 2 / α ^ 2 = ρ ^ 4 / (4 * α ^ 4) by rw [hm_eq]; ring]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hn
    rw [div_le_div_iff₀ hnr_pos (by positivity),
      show L_n * (92928 * (m : ℝ) ^ 2) = (92928 * L_n * ((m : ℝ) ^ 2 / α ^ 2)) * α ^ 2 by
        field_simp [hα0.ne']]
    exact (mul_le_mul_of_nonneg_right hn_m (by positivity)).trans_eq (mul_comm _ _)
  have hL_n_div_rho : L_n / (n : ℝ) ≤ α ^ 4 / (92928 * ρ ^ 6) := by
    have hn_rho : 92928 * L_n * (ρ ^ 6 / α ^ 4) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hn
    rw [div_le_div_iff₀ hnr_pos (by positivity),
      show L_n * (92928 * ρ ^ 6) = (92928 * L_n * (ρ ^ 6 / α ^ 4)) * α ^ 4 by
        field_simp [hα0.ne']]
    exact (mul_le_mul_of_nonneg_right hn_rho (by positivity)).trans_eq (mul_comm _ _)
  refine ⟨Good, hGood_meas, hGood_prob, fun S hS k ↦ (hS.1 k trivial).2, ?_, ?_⟩
  · intro S hS h hh i v hv
    have hS1 := hS.2.1; simp only [Good₁, Set.mem_iInter] at hS1
    have hS_cell : |bucketQuantileError 𝒮 q h v (g i) -
        bucketQuantileError (empiricalScoreMeasure S) q h v (g i)| ≤ _ :=
      hS1 (h, i, v) (Finset.mem_product.mpr ⟨hh, Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩⟩)
    have hprob_le1 : 𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) ≤ 1 :=
      measureReal_le_one
    have hfrac : 2 * L₁ / (n : ℝ) ≤ (9 / (4 * 92928)) * (α ^ 2 / (m : ℝ) ^ 2) := calc
      2 * L₁ / (n : ℝ) ≤ 2 * ((9 / 8) * L_n) / (n : ℝ) := by gcongr
      _ = (9 / 4) * (L_n / (n : ℝ)) := by ring
      _ ≤ (9 / 4) * (α ^ 2 / (92928 * (m : ℝ) ^ 2)) := by gcongr
      _ = (9 / (4 * 92928)) * (α ^ 2 / (m : ℝ) ^ 2) := by ring
    have hsqrt_le : 3 * Real.sqrt (2 * L₁ *
          𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) ≤
        (9 / 608) * (α / (m : ℝ)) := by
      have hsq_le : 2 * L₁ * 𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ) ≤
          ((3 / 608) * (α / (m : ℝ))) ^ 2 := calc
        2 * L₁ * 𝒮.real (levelGroupSet h v (g i) ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)
            ≤ 2 * L₁ * 1 / (n : ℝ) := by gcongr
        _ = 2 * L₁ / (n : ℝ) := by ring
        _ ≤ (9 / (4 * 92928)) * (α ^ 2 / (m : ℝ) ^ 2) := hfrac
        _ ≤ ((3 / 608) * (α / (m : ℝ))) ^ 2 := by
            rw [show ((3 / 608) * (α / (m : ℝ))) ^ 2 =
              (9 / (4 * 92416)) * (α ^ 2 / (m : ℝ) ^ 2) by ring]
            gcongr; norm_num
      have hsq := Real.sqrt_le_sqrt hsq_le; rw [Real.sqrt_sq (by positivity)] at hsq; linarith
    have hlin_le : 2 * L₁ / (n : ℝ) ≤ (9 / 371712) * (α / (m : ℝ)) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hαm_le1 : α / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (hα1.trans hm_ge1)
      calc 2 * L₁ / (n : ℝ) ≤ (9 / (4 * 92928)) * (α ^ 2 / (m : ℝ) ^ 2) := hfrac
        _ = (9 / 371712) * ((α / (m : ℝ)) * (α / (m : ℝ))) := by ring
        _ ≤ (9 / 371712) * ((α / (m : ℝ)) * 1) := by gcongr
        _ = (9 / 371712) * (α / (m : ℝ)) := by ring
    have hnn : 0 ≤ α / (m : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right (by norm_num : (9 / 608 : ℝ) + 9 / 371712 ≤ 1 / 60) hnn,
      show (1 / 60 : ℝ) * (α / (m : ℝ)) = α / (60 * (m : ℝ)) by ring]
  · intro S hS h hh
    have hS2 := hS.2.2; simp only [Good₂, Set.mem_iInter] at hS2
    have hS_cell : |((n : ℝ))⁻¹ * (∑ k : Fin n,
          ProbabilityTheory.pinballLoss q (S k).2 (h (S k).1)) -
        ∫ p, ProbabilityTheory.pinballLoss q p.2 (h p.1) ∂𝒮| ≤
          (1 - 0) * Real.sqrt (L₂ / (2 * (n : ℝ))) :=
      hS2 h hh
    rw [sub_zero, one_mul] at hS_cell
    rw [pinballRisk_empiricalScoreMeasure S q
      (measurable_of_mem_mvpModelFinset hg hf₀ (K₁ + 1) h hh), pinballRisk_def]
    refine hS_cell.trans ?_
    have h1 : L₂ / (2 * (n : ℝ)) ≤ ((3 / 1216) * (α ^ 2 / ρ ^ 3)) ^ 2 := calc
      L₂ / (2 * (n : ℝ)) ≤ ((9 / 8) * L_n) / (2 * (n : ℝ)) := by gcongr
      _ = (9 / 16) * (L_n / (n : ℝ)) := by ring
      _ ≤ (9 / 16) * (α ^ 4 / (92928 * ρ ^ 6)) := by gcongr
      _ = (9 / (16 * 92928)) * ((α ^ 2 / ρ ^ 3) ^ 2) := by ring
      _ ≤ ((3 / 1216) * (α ^ 2 / ρ ^ 3)) ^ 2 := by
          rw [show ((3 / 1216) * (α ^ 2 / ρ ^ 3)) ^ 2 =
            (9 / (16 * 92416)) * ((α ^ 2 / ρ ^ 3) ^ 2) by ring]
          gcongr; norm_num
    rw [← Real.sqrt_sq (show 0 ≤ (3 / 1216) * (α ^ 2 / ρ ^ 3) by positivity)]
    exact Real.sqrt_le_sqrt h1

private theorem batchMVPStep_pop_pinball_progress_ge_two {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 < α)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α))
    {empS : Measure (𝒳 × ℝ)} [IsFiniteMeasure empS]
    {ft : 𝒳 → ℝ} (hft_meas : Measurable ft) (hft_grid : Set.range ft ⊆ (unitGrid m : Set ℝ))
    (hnot : ¬ IsApproxQuantileMulticalibrated empS q α g ft)
    (hgood : ∀ i : ι, ∀ v ∈ unitGrid m,
      |bucketQuantileError (μ𝒳 ⊗ₘ κ𝒮) q ft v (g i) -
          bucketQuantileError empS q ft v (g i)| ≤ α / (60 * (m : ℝ))) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    let vi := mvpSelectedPair empS m q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    ∃ v' ∈ unitGrid m,
      pinballRisk 𝒮 q (patchModel ft Bt (v' - vi.1)) ≤
        pinballRisk 𝒮 q ft - (2 / 15) * (α ^ 2 / ρ ^ 3) := by
  classical
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hm : 1 ≤ m := by omega
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hft_Icc : ∀ x : 𝒳, ft x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ mem_Icc_of_mem_unitGrid (hft_grid ⟨x, rfl⟩)
  have hft_int := integrable_fst_of_mem_Icc (𝒮 := 𝒮) hft_meas hft_Icc
  have hs_int : Integrable Prod.snd 𝒮 := integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  let vi := mvpSelectedPair empS m q g ft
  let Bt := levelGroupSet ft vi.1 (g vi.2)
  have hBt_meas : MeasurableSet Bt := measurableSet_levelGroupSet hft_meas vi.1 (hg vi.2)
  have herr_emp_gt := div_lt_bucketQuantileError_mvpSelectedPair empS hm hg hft_grid hnot
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hfrac_ge : (2 / 3) * (α / (m : ℝ)) ≤ α / ((m : ℝ) + 1) := by
    rw [show (2 / 3) * (α / (m : ℝ)) = α * (2 / (3 * (m : ℝ))) by ring,
      show α / ((m : ℝ) + 1) = α * (1 / ((m : ℝ) + 1)) by ring]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hα0.le
  have herr_pop_gt : (13 / 20) * (α / (m : ℝ)) < bucketQuantileError 𝒮 q ft vi.1 (g vi.2) := by
    have hdiff :=
      (abs_sub_le_iff.mp (hgood vi.2 vi.1 (mvpSelectedPair_mem_unitGrid empS m q g ft))).2
    linarith [show (13 / 20) * (α / (m : ℝ)) = (2 / 3) * (α / (m : ℝ)) - α / (60 * (m : ℝ)) by ring]
  have hS_Bt_ne0 : 𝒮 (Bt ×ˢ Set.univ) ≠ 0 := fun h0 ↦ by
    have hb0 : bucketQuantileError 𝒮 q ft vi.1 (g vi.2) = 0 := by
      rw [bucketQuantileError_def]; change 𝒮.real (Bt ×ˢ Set.univ) * _ = 0; simp [Measure.real, h0]
    have : 0 < (13 / 20) * (α / (m : ℝ)) := by positivity
    linarith
  have hμ_Bt_ne0 : μ𝒳 Bt ≠ 0 := by rwa [← compProd_prod_univ μ𝒳 κ𝒮 hBt_meas]
  let _ : IsProbabilityMeasure (μ𝒳[|Bt]) := cond_isProbabilityMeasure hμ_Bt_ne0
  let _ : IsProbabilityMeasure (𝒮[|Bt ×ˢ Set.univ]) := cond_isProbabilityMeasure hS_Bt_ne0
  rcases exists_const_quantile_compProd (μ𝒳[|Bt]) hcont hq0 hq1 with ⟨vStar, hvStar, hcons_const⟩
  have hcons_shift :
      IsMarginalQuantileConsistent (𝒮[|Bt ×ˢ Set.univ]) q (fun x ↦ ft x + (vStar - vi.1)) := by
    rw [isMarginalQuantileConsistent_iff, cond_shiftedScoreCDF_eq_const 𝒮 hft_meas (hg vi.2),
      add_sub_cancel]
    rwa [← cond_compProd_univ_eq μ𝒳 κ𝒮 hBt_meas, isMarginalQuantileConsistent_iff] at hcons_const
  have herr_le : (13 / 20) * (α / (m : ℝ)) ≤ 𝒮.real (Bt ×ˢ Set.univ) *
      ((𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1} - q) ^ 2 := by
    refine herr_pop_gt.le.trans (le_of_eq ?_)
    rw [bucketQuantileError_def]; dsimp [Bt]; congr 1; ring
  have hLip_Bt := isLipschitzShiftedScore_cond_compProd μ𝒳 hcont hL hBt_meas hμ_Bt_ne0
  let fStar : 𝒳 → ℝ := patchModel ft Bt (vStar - vi.1)
  have hstep1 := pinballRisk_patchModel_le hBt_meas hft_meas hft_int hs_int hρ_pos herr_le
    (fun _ ↦ hLip_Bt) (fun _ ↦ hcons_shift)
  let v' : ℝ := roundToGrid m vStar
  have hv'_dist := abs_sub_roundToGrid_le hm hvStar.1 hvStar.2
  have hfStar_meas : Measurable fStar := measurable_patchModel hft_meas hBt_meas (vStar - vi.1)
  have hfStar_int : Integrable (fun p : 𝒳 × ℝ ↦ fStar p.1) 𝒮 :=
    integrable_fst_of_mem_Icc (a := -1) (b := 2) hfStar_meas fun x ↦ by
      have hvi_Icc := mem_Icc_of_mem_unitGrid (mvpSelectedPair_mem_unitGrid empS m q g ft)
      by_cases hx : x ∈ Bt <;> simp only [fStar, hx, patchModel_of_mem, patchModel_of_not_mem,
        not_false_eq_true, Set.mem_Icc]
      · exact ⟨by linarith [(hft_Icc x).1, hvStar.1, hvi_Icc.2],
          by linarith [(hft_Icc x).2, hvStar.2, hvi_Icc.1]⟩
      · exact ⟨by linarith [(hft_Icc x).1], by linarith [(hft_Icc x).2]⟩
  have hcons_fStar : IsMarginalQuantileConsistent (𝒮[|Bt ×ˢ Set.univ]) q fStar := by
    rw [isMarginalQuantileConsistent_iff] at hcons_shift ⊢; rw [← hcons_shift]
    have hBu : MeasurableSet (Bt ×ˢ (Set.univ : Set ℝ)) := hBt_meas.prod MeasurableSet.univ
    have hinter : (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ fStar p.1} =
        (Bt ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + (vStar - vi.1)} := by
      ext ⟨x, s⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq]; exact and_congr_right fun hx ↦ by simp [fStar, hx]
    simp only [Measure.real, ProbabilityTheory.cond_apply hBu, hinter]
  have hpatch_eq : patchModel ft Bt (v' - vi.1) = patchModel fStar Bt (v' - vStar) := by
    dsimp [fStar]; rw [patchModel_patchModel_same]; congr 1; ring
  have hstep2 : pinballRisk 𝒮 q (patchModel ft Bt (v' - vi.1)) - pinballRisk 𝒮 q fStar ≤
      ρ / (8 * (m : ℝ) ^ 2) := by
    rw [hpatch_eq, pinballRisk_patchModel_sub_eq q hBt_meas (v' - vStar) hfStar_int hs_int]
    have hinv_ne_top : (𝒮 (Bt ×ˢ Set.univ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS_Bt_ne0
    have hpert := pinballRisk_perturb_of_consistent_le hρ_pos hLip_Bt hfStar_meas
      (hfStar_int.restrict.smul_measure hinv_ne_top)
      (hs_int.restrict.smul_measure hinv_ne_top) hcons_fStar (v' - vStar)
    have hsq_le : (v' - vStar) ^ 2 ≤ 1 / (4 * (m : ℝ) ^ 2) := by
      have habs : |v' - vStar| ≤ 1 / (2 * (m : ℝ)) := by rwa [abs_sub_comm] at hv'_dist
      rw [← sq_abs (v' - vStar)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
        (le_of_eq (by field_simp [hm_pos.ne']; ring))
    have hpert' : pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q (fun x ↦ fStar x + (v' - vStar)) -
        pinballRisk (𝒮[|Bt ×ˢ Set.univ]) q fStar ≤ ρ / (8 * (m : ℝ) ^ 2) :=
      hpert.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le hρ_pos.le) zero_le_two).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hpert' measureReal_nonneg).trans
      ((mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)).trans_eq (one_mul _))
  have halg : -(((13 / 20) * (α / (m : ℝ))) / (2 * ρ)) + ρ / (8 * (m : ℝ) ^ 2) =
      -(3 / 20) * (α ^ 2 / ρ ^ 3) := by rw [hm_eq]; field_simp [hα0.ne', hρ_pos.ne']; ring
  refine ⟨v', roundToGrid_mem_unitGrid m vStar, ?_⟩
  have hαρ_nn : 0 ≤ α ^ 2 / ρ ^ 3 := by positivity
  have h215 : -(3 / 20 : ℝ) * (α ^ 2 / ρ ^ 3) ≤ -(2 / 15) * (α ^ 2 / ρ ^ 3) := by linarith
  linarith [hstep1, hstep2, halg, h215]

private theorem batchMVPStep_pop_pinball_progress_eq_one {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 < α) (hm_eq : ((1 : ℕ) : ℝ) = ρ ^ 2 / (2 * α))
    {empS : Measure (𝒳 × ℝ)} [IsFiniteMeasure empS]
    {ft : 𝒳 → ℝ} (hft_meas : Measurable ft) (hft_grid : Set.range ft ⊆ (unitGrid 1 : Set ℝ))
    (hnot : ¬ IsApproxQuantileMulticalibrated empS q α g ft)
    (hgood : ∀ i : ι, ∀ v ∈ unitGrid 1,
      |bucketQuantileError (μ𝒳 ⊗ₘ κ𝒮) q ft v (g i) -
          bucketQuantileError empS q ft v (g i)| ≤ α / (60 * ((1 : ℕ) : ℝ))) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    let vi := mvpSelectedPair empS 1 q g ft
    let Bt := levelGroupSet ft vi.1 (g vi.2)
    ∃ v' ∈ unitGrid 1,
      pinballRisk 𝒮 q (patchModel ft Bt (v' - vi.1)) ≤
        pinballRisk 𝒮 q ft - (2 / 15) * (α ^ 2 / ρ ^ 3) := by
  classical
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hρ1 : 1 ≤ ρ := one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
  have hα_eq : α = ρ ^ 2 / 2 := by
    rw [Nat.cast_one] at hm_eq; linarith [(eq_div_iff (by positivity : 2 * α ≠ 0)).mp hm_eq]
  have hft_int := integrable_fst_of_mem_Icc (𝒮 := 𝒮) hft_meas
    fun x ↦ mem_Icc_of_mem_unitGrid (hft_grid ⟨x, rfl⟩)
  have hs_int : Integrable Prod.snd 𝒮 := integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  have hnot_ex : ∃ i₀ : ι, α < ∑ v ∈ unitGrid 1, bucketQuantileError empS q ft v (g i₀) := by
    rw [isApproxQuantileMulticalibrated_iff, not_forall] at hnot; rcases hnot with ⟨i₀, hi₀⟩
    push Not at hi₀; exact ⟨i₀, by rwa [← mul_quantileCalibError_eq_sum empS q ft (hg i₀) hft_grid]⟩
  rcases hnot_ex with ⟨i₀, hi₀⟩
  have hsum_pop_gt : (29 / 30) * α < ∑ v ∈ unitGrid 1, bucketQuantileError 𝒮 q ft v (g i₀) := by
    have hsum := Finset.sum_le_sum fun v hv ↦ show bucketQuantileError empS q ft v (g i₀) ≤
        bucketQuantileError 𝒮 q ft v (g i₀) + α / 60 by
      have hg_v := hgood i₀ v hv; rw [Nat.cast_one, mul_one] at hg_v
      linarith [(abs_sub_le_iff.mp hg_v).2]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_unitGrid le_rfl, nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  have h0_mem : (0 : ℝ) ∈ unitGrid 1 := zero_mem_unitGrid 1
  have h1_mem : (1 : ℝ) ∈ unitGrid 1 := one_mem_unitGrid le_rfl
  have hgrid_eq : unitGrid 1 = {0, 1} := by
    ext v; rw [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨unitGrid_one_mem_cases, by rintro (rfl | rfl); exacts [h0_mem, h1_mem]⟩
  have hsum_pop_eq : ∑ v ∈ unitGrid 1, bucketQuantileError 𝒮 q ft v (g i₀) =
      𝒮.real (levelGroupSet ft 0 (g i₀) ×ˢ (Set.univ : Set ℝ)) * q ^ 2 +
        𝒮.real (levelGroupSet ft 1 (g i₀) ×ˢ (Set.univ : Set ℝ)) * (1 - q) ^ 2 := by
    have hbe := bucketQuantileError_unitGrid_one_eq (q := q) μ𝒳 κ𝒮 hcont hft_meas (hg i₀)
    rw [hgrid_eq, Finset.sum_pair zero_ne_one, hbe.1, hbe.2]
  have hsum_mass : 𝒮.real (levelGroupSet ft 0 (g i₀) ×ˢ (Set.univ : Set ℝ)) +
      𝒮.real (levelGroupSet ft 1 (g i₀) ×ˢ (Set.univ : Set ℝ)) ≤ 1 := by
    have h := sum_unitGrid_bucket_mass_le_one 𝒮 (m := 1) hft_meas (hg i₀)
    rwa [hgrid_eq, Finset.sum_pair zero_ne_one] at h
  have hmax_gt : (29 / 60) * ρ ^ 2 < max (q ^ 2) ((1 - q) ^ 2) := by
    let p0 := 𝒮.real (levelGroupSet ft 0 (g i₀) ×ˢ (Set.univ : Set ℝ))
    let p1 := 𝒮.real (levelGroupSet ft 1 (g i₀) ×ˢ (Set.univ : Set ℝ))
    have hp0 : 0 ≤ p0 := measureReal_nonneg; have hp1 : 0 ≤ p1 := measureReal_nonneg
    have hle_max : p0 * q ^ 2 + p1 * (1 - q) ^ 2 ≤ max (q ^ 2) ((1 - q) ^ 2) := by
      calc p0 * q ^ 2 + p1 * (1 - q) ^ 2
          ≤ (p0 + p1) * max (q ^ 2) ((1 - q) ^ 2) := by
            rw [add_mul]; gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ ≤ 1 * max (q ^ 2) ((1 - q) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_mass (le_max_of_le_left (sq_nonneg q))
        _ = max (q ^ 2) ((1 - q) ^ 2) := one_mul _
    rw [hsum_pop_eq, hα_eq] at hsum_pop_gt; linarith
  have htwo_thirds : (2 / 3) * ρ < q ∨ (2 / 3) * ρ < 1 - q := by
    by_contra hboth; push Not at hboth
    have hq_sq := (pow_le_pow_left₀ hq0 hboth.1 2).trans (le_of_eq (by ring : _ = (4 / 9) * ρ ^ 2))
    have h1q_sq := (pow_le_pow_left₀ (by linarith) hboth.2 2).trans
      (le_of_eq (by ring : _ = (4 / 9) * ρ ^ 2))
    nlinarith [max_le hq_sq h1q_sq, sq_pos_of_pos hρ_pos]
  let vi := mvpSelectedPair empS 1 q g ft
  let Bt := levelGroupSet ft vi.1 (g vi.2)
  have hBt_meas : MeasurableSet Bt := measurableSet_levelGroupSet hft_meas vi.1 (hg vi.2)
  have herr_emp_gt : α / 2 < bucketQuantileError empS q ft vi.1 (g vi.2) := by
    have hdiv := div_lt_bucketQuantileError_mvpSelectedPair empS le_rfl hg hft_grid hnot
    rwa [Nat.cast_one, one_add_one_eq_two] at hdiv
  have herr_pop_gt : (29 / 120) * ρ ^ 2 < bucketQuantileError 𝒮 q ft vi.1 (g vi.2) := by
    have hg_vi := hgood vi.2 vi.1 (mvpSelectedPair_mem_unitGrid empS 1 q g ft)
    rw [Nat.cast_one, mul_one] at hg_vi
    linarith [(abs_sub_le_iff.mp hg_vi).2,
      show (29 / 120) * ρ ^ 2 = α / 2 - α / 60 by rw [hα_eq]; ring]
  have hpBt_gt : (1 / 5) * ρ ^ 2 < 𝒮.real (Bt ×ˢ (Set.univ : Set ℝ)) := by
    linarith [bucketQuantileError_le_prob 𝒮 q hq0 hq1 ft vi.1 (g vi.2)]
  have hS_Bt_ne0 : 𝒮 (Bt ×ˢ Set.univ) ≠ 0 := fun h0 ↦ by
    have : 0 < (1 / 5) * ρ ^ 2 := by positivity
    simp [Measure.real, h0] at hpBt_gt; linarith
  have hμ_Bt_ne0 : μ𝒳 Bt ≠ 0 := by rwa [← compProd_prod_univ μ𝒳 κ𝒮 hBt_meas]
  let _ : IsProbabilityMeasure (𝒮[|Bt ×ˢ Set.univ]) := cond_isProbabilityMeasure hS_Bt_ne0
  have hinv_ne_top : (𝒮 (Bt ×ˢ Set.univ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS_Bt_ne0
  have hft_int_c : Integrable (fun p : 𝒳 × ℝ ↦ ft p.1) (𝒮[|Bt ×ˢ Set.univ]) :=
    hft_int.restrict.smul_measure hinv_ne_top
  have hs_int_c : Integrable Prod.snd (𝒮[|Bt ×ˢ Set.univ]) :=
    hs_int.restrict.smul_measure hinv_ne_top
  have hLip_Bt := isLipschitzShiftedScore_cond_compProd μ𝒳 hcont hL hBt_meas hμ_Bt_ne0
  obtain ⟨hH0_cond, hH1_cond⟩ := cond_compProd_le_zero_and_one μ𝒳 κ𝒮 hcont hBt_meas hμ_Bt_ne0
  have hbounds := shiftedScoreCDF_integral_bounds (𝒮 := 𝒮[|Bt ×ˢ Set.univ]) hρ_pos hLip_Bt
    (f := fun _ : 𝒳 ↦ (0 : ℝ)) measurable_const zero_le_one
  simp only [zero_add] at hbounds; rw [hH0_cond, hH1_cond] at hbounds
  have hhalf_le : 1 - 1 / (2 * ρ) ≤ ρ / 2 := by
    have : 0 ≤ (ρ - 1) ^ 2 / (2 * ρ) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [show ρ / 2 - (1 - 1 / (2 * ρ)) = (ρ - 1) ^ 2 / (2 * ρ) by
      field_simp [hρ_pos.ne']; ring]
  have hρ_le_cub : (2 / 15) * (α ^ 2 / ρ ^ 3) ≤ (1 / 30) * ρ ^ 3 := by
    rw [show (2 / 15) * (α ^ 2 / ρ ^ 3) = (1 / 30) * ρ by
      rw [hα_eq]; field_simp [hρ_pos.ne']; ring]
    nlinarith
  rcases unitGrid_one_mem_cases (mvpSelectedPair_mem_unitGrid empS 1 q g ft) with hvi0 | hvi1
  · have hq_gt : (2 / 3) * ρ < q := htwo_thirds.resolve_right fun h1q ↦ by
      have herr_le : bucketQuantileError 𝒮 q ft vi.1 (g vi.2) ≤ q ^ 2 := by
        rw [hvi0, (bucketQuantileError_unitGrid_one_eq (q := q) μ𝒳 κ𝒮 hcont hft_meas (hg vi.2)).1]
        exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
      nlinarith
    refine ⟨1, h1_mem, ?_⟩
    have hsub := pinballRisk_patchModel_sub_eq q hBt_meas (1 - vi.1) hft_int hs_int
    rw [pinballRisk_add_const_sub_eq q hft_meas hft_int_c hs_int_c (1 - vi.1),
      show 1 - vi.1 = 1 by rw [hvi0, sub_zero], one_mul] at hsub
    have hint_eq : (∫ τ in (0 : ℝ)..1,
          (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + τ}) =
        ∫ τ in (0 : ℝ)..1, (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ τ} :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [cond_shiftedScoreCDF_eq_const 𝒮 hft_meas (hg vi.2),
          show vi.1 + τ = τ by rw [hvi0, zero_add]]
    rw [hint_eq] at hsub
    have hdiff_le : (∫ τ in (0 : ℝ)..1,
          (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ τ}) - q ≤ -(ρ / 6) := by
      linarith [hbounds.2]
    have hmul_le := (mul_le_mul_of_nonneg_left hdiff_le measureReal_nonneg).trans
      (mul_le_mul_of_nonpos_right hpBt_gt.le (by linarith))
    rw [show (1 / 5 : ℝ) * ρ ^ 2 * -(ρ / 6) = -((1 / 30 : ℝ) * ρ ^ 3) by ring] at hmul_le
    rw [show (1 : ℝ) - vi.1 = 1 by rw [hvi0, sub_zero]]; linarith
  · have h1q_gt : (2 / 3) * ρ < 1 - q := htwo_thirds.resolve_left fun hq ↦ by
      have herr_le : bucketQuantileError 𝒮 q ft vi.1 (g vi.2) ≤ (1 - q) ^ 2 := by
        rw [hvi1, (bucketQuantileError_unitGrid_one_eq (q := q) μ𝒳 κ𝒮 hcont hft_meas (hg vi.2)).2]
        exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
      nlinarith
    refine ⟨0, h0_mem, ?_⟩
    have hsub := pinballRisk_patchModel_sub_eq q hBt_meas (0 - vi.1) hft_int hs_int
    rw [pinballRisk_add_const_sub_eq q hft_meas hft_int_c hs_int_c (0 - vi.1),
      show 0 - vi.1 = -1 by rw [hvi1, zero_sub]] at hsub
    have hint_eq : (∫ τ in (0 : ℝ)..(-1),
          (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ ft p.1 + τ}) =
        -(∫ τ in (0 : ℝ)..1, (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ τ}) := by
      rw [intervalIntegral.integral_congr fun τ _ ↦ by
          rw [cond_shiftedScoreCDF_eq_const 𝒮 hft_meas (hg vi.2),
            show vi.1 + τ = 1 + τ by rw [hvi1]]]
      have hdir := shiftedScoreCDF_integral_neg (𝒮[|Bt ×ˢ Set.univ]) (fun _ : 𝒳 ↦ (1 : ℝ)) (-1)
      simp only [neg_neg] at hdir; rw [hdir]; congr 1
      exact intervalIntegral.integral_congr fun τ _ ↦ by congr 1; ext p; simp [add_neg_cancel]
    rw [hint_eq] at hsub
    have hdiff_le : -(∫ τ in (0 : ℝ)..1,
          (𝒮[|Bt ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ τ}) - (-1) * q ≤ -(ρ / 6) := by
      linarith [hbounds.1]
    have hmul_le := (mul_le_mul_of_nonneg_left hdiff_le measureReal_nonneg).trans
      (mul_le_mul_of_nonpos_right hpBt_gt.le (by linarith))
    rw [show (1 / 5 : ℝ) * ρ ^ 2 * -(ρ / 6) = -((1 / 30 : ℝ) * ρ ^ 3) by ring] at hmul_le
    rw [show (0 : ℝ) - vi.1 = -1 by rw [hvi1, zero_sub]]; linarith

private theorem batchMVPRun_emp_pinballRisk_telescope {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {S : Fin n → 𝒳 × ℝ} (K₁ : ℕ)
    (hgood₁ : ∀ h ∈ mvpModelFinset m g (mvpInitModel m f) K₁, ∀ i : ι, ∀ v ∈ unitGrid m,
      |bucketQuantileError (μ𝒳 ⊗ₘ κ𝒮) q h v (g i) -
          bucketQuantileError (empiricalScoreMeasure S) q h v (g i)| ≤ α / (60 * (m : ℝ)))
    (hgood₂ : ∀ h ∈ mvpModelFinset m g (mvpInitModel m f) (K₁ + 1),
      |pinballRisk (empiricalScoreMeasure S) q h - pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q h| ≤
        (3 / 1216) * (α ^ 2 / ρ ^ 3)) :
    ∀ k : ℕ, k ≤ K₁ + 1 →
      (∀ t < k, ¬ IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
        (batchMVPRun (empiricalScoreMeasure S) m q α g f t)) →
      pinballRisk (empiricalScoreMeasure S) q
          (batchMVPRun (empiricalScoreMeasure S) m q α g f k) ≤
        pinballRisk (empiricalScoreMeasure S) q (mvpInitModel m f) -
          (k : ℝ) * (α ^ 2 / (8 * ρ ^ 3))
  | 0, _, _ => by simp
  | k + 1, hk_le, hunc => by
      let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
      let empS : Measure (𝒳 × ℝ) := empiricalScoreMeasure S
      have hk_le_K₁ : k ≤ K₁ := Nat.le_of_lt_succ hk_le
      have ih := batchMVPRun_emp_pinballRisk_telescope μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα0 hm hm_eq
        hf K₁ hgood₁ hgood₂ k (hk_le_K₁.trans (Nat.le_succ K₁))
        fun t ht ↦ hunc t (Nat.lt_succ_of_lt ht)
      let ft : 𝒳 → ℝ := batchMVPRun empS m q α g f k
      have hft_mem_k := batchMVPRun_mem_mvpModelFinset empS m q α g f k
      have hft_mem_K₁ := mvpModelFinset_mono m g (mvpInitModel m f) hk_le_K₁ hft_mem_k
      have hft_mem_K₁1 := mvpModelFinset_subset_succ m g (mvpInitModel m f) K₁ hft_mem_K₁
      have hft_meas := measurable_batchMVPRun empS m q α hg hf k
      have hft_grid := batchMVPRun_range_subset_unitGrid empS m q α g f k
      have hft_not := hunc k (Nat.lt_succ_self k)
      have hpop : ∃ v' ∈ unitGrid m,
          let vi := mvpSelectedPair empS m q g ft
          pinballRisk 𝒮 q (patchModel ft (levelGroupSet ft vi.1 (g vi.2)) (v' - vi.1)) ≤
            pinballRisk 𝒮 q ft - (2 / 15) * (α ^ 2 / ρ ^ 3) := by
        rcases Nat.eq_or_lt_of_le hm with rfl | hm_lt
        · exact batchMVPStep_pop_pinball_progress_eq_one μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα0 hm_eq
            hft_meas hft_grid hft_not fun i v hv ↦ hgood₁ ft hft_mem_K₁ i v hv
        · exact batchMVPStep_pop_pinball_progress_ge_two μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα0 hm_lt
            hm_eq hft_meas hft_grid hft_not fun i v hv ↦ hgood₁ ft hft_mem_K₁ i v hv
      rcases hpop with ⟨v', hv'_mem, hpop_le⟩
      let vi := mvpSelectedPair empS m q g ft
      let fTilde : 𝒳 → ℝ := patchModel ft (levelGroupSet ft vi.1 (g vi.2)) (v' - vi.1)
      have hfTilde_mem : fTilde ∈ mvpModelFinset m g (mvpInitModel m f) (K₁ + 1) :=
        mvpModelFinset_mono m g (mvpInitModel m f) hk_le
          ((mem_mvpModelFinset_succ_iff _ _ _ _ _).mpr
            ⟨ft, hft_mem_k, vi.1, mvpSelectedPair_mem_unitGrid empS m q g ft,
              vi.2, v', hv'_mem, rfl⟩)
      have hstep_emp_le : pinballRisk empS q (batchMVPStep empS m q α g ft) ≤
          pinballRisk empS q fTilde := by
        rw [batchMVPStep_of_not_multicalibrated hft_not]
        exact pinballRisk_mvpSelectedNewVal_le empS m q g ft hv'_mem
      have herr_fTilde := (abs_sub_le_iff.mp (hgood₂ fTilde hfTilde_mem)).1
      have herr_ft := (abs_sub_le_iff.mp (hgood₂ ft hft_mem_K₁1)).2
      have hρ_pos := lt_of_lt_of_le zero_lt_one (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
      have hαρ_nn : 0 ≤ α ^ 2 / ρ ^ 3 := by positivity
      have hstep_drop : pinballRisk empS q (batchMVPStep empS m q α g ft) ≤
          pinballRisk empS q ft - α ^ 2 / (8 * ρ ^ 3) := by
        linarith [show (2 / 15 : ℝ) * (α ^ 2 / ρ ^ 3) - 2 * ((3 / 1216) * (α ^ 2 / ρ ^ 3)) =
            (1171 / 9120) * (α ^ 2 / ρ ^ 3) by ring,
          show α ^ 2 / (8 * ρ ^ 3) = (1140 / 9120) * (α ^ 2 / ρ ^ 3) by ring]
      rw [batchMVPRun_succ, Nat.cast_add, Nat.cast_one]
      change pinballRisk empS q (batchMVPStep empS m q α g ft) ≤
        pinballRisk empS q (mvpInitModel m f) - ((k : ℝ) + 1) * (α ^ 2 / (8 * ρ ^ 3))
      linarith

private theorem batchMVP_sample_complexity_good_event {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (hn : batchMVPSampleBound α ρ (Fintype.card ι) δ ≤ (n : ℝ)) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    ∃ Good : Set (Fin n → 𝒳 × ℝ),
      MeasurableSet Good ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real Good ∧
        ∀ S ∈ Good, ∃ T : ℕ, (T : ℝ) ≤ 8 * ρ ^ 3 / α ^ 2 ∧
          IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T) := by
  classical
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hρ1 : 1 ≤ ρ := one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ hS ↦ False.elim hS⟩; simp [Measure.real]; linarith
  · push Not at hδ1
    by_cases hα1 : 1 < α
    · refine ⟨Set.univ, MeasurableSet.univ, ?_,
        fun S _ ↦ ⟨0, by rw [Nat.cast_zero]; positivity, ?_⟩⟩
      · rw [probReal_univ]; linarith
      · rw [batchMVPRun_zero]
        exact multicalibrated_of_one_lt_alpha (empiricalScoreMeasure S) hq0 hq1 hα1 hg
          (measurable_mvpInitModel m hf) (fun _ ⟨x, hx⟩ ↦ hx ▸ mvpInitModel_mem_unitGrid m f x)
    · push Not at hα1
      obtain ⟨Good, hGood_meas, hGood_prob, hGood_Icc, hGood₁, hGood₂⟩ :=
        batchMVP_good_sample_event μ𝒳 κ𝒮 hcont hρ1 hg hq0 hq1 hα hα1 hm hm_eq hf hδ hδ1 hn
      refine ⟨Good, hGood_meas, hGood_prob, fun S hS ↦ ?_⟩
      let K₁ : ℕ := Nat.floor (8 * ρ ^ 3 / α ^ 2)
      let empS : Measure (𝒳 × ℝ) := empiricalScoreMeasure S
      have hex : ∃ t < K₁ + 1, IsApproxQuantileMulticalibrated empS q α g
          (batchMVPRun empS m q α g f t) := by
        by_contra hall; push Not at hall
        have htel := batchMVPRun_emp_pinballRisk_telescope μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq
          hf K₁ (hGood₁ S hS) (hGood₂ S hS) (K₁ + 1) le_rfl hall
        have hlo := pinballRisk_nonneg empS hq0 hq1 (batchMVPRun empS m q α g f (K₁ + 1))
        have hhi : pinballRisk empS q (mvpInitModel m f) ≤ 1 := by
          rw [pinballRisk_empiricalScoreMeasure S q (measurable_mvpInitModel m hf)]
          have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
          calc ((n : ℝ))⁻¹ *
                ∑ k : Fin n, ProbabilityTheory.pinballLoss q (S k).2 (mvpInitModel m f (S k).1)
              ≤ ((n : ℝ))⁻¹ * ∑ _k : Fin n, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ pinballLoss_le_one hq0 hq1
                  (mem_Icc_of_mem_unitGrid (mvpInitModel_mem_unitGrid m f (S k).1)).1
                  (mem_Icc_of_mem_unitGrid (mvpInitModel_mem_unitGrid m f (S k).1)).2
                  (hGood_Icc S hS k).1 (hGood_Icc S hS k).2) (by positivity)
            _ = 1 := by simp [inv_mul_cancel₀ hnr_pos.ne']
        have hK_gt : 8 * ρ ^ 3 / α ^ 2 < ((K₁ + 1 : ℕ) : ℝ) := by
          dsimp only [K₁]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hprod_gt : 1 < ((K₁ + 1 : ℕ) : ℝ) * (α ^ 2 / (8 * ρ ^ 3)) :=
          (by field_simp [hρ_pos.ne', hα.ne'] :
            (1 : ℝ) = (8 * ρ ^ 3 / α ^ 2) * (α ^ 2 / (8 * ρ ^ 3))) ▸
              mul_lt_mul_of_pos_right hK_gt (by positivity)
        linarith
      rcases hex with ⟨T, hT_lt, hT_cal⟩
      exact ⟨T, (Nat.cast_le.mpr (Nat.le_of_lt_succ hT_lt)).trans (Nat.floor_le (by positivity)),
        hT_cal⟩

/-- Theorem 4.2 (`thm:BatchMVP_sample_complexity`, `main.tex`, lines 670--677): if
$\mathcal{S} = \mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$ is continuous and
$\rho$-Lipschitz, $m = \rho^2 / (2\alpha)$ ($1 \le m$), and
$n \ge \mathrm{batchMVPSampleBound}(\alpha, \rho, |\mathcal{G}|, \delta)$, then with probability at
least $1 - \delta$ over $S \sim \mathcal{S}^n$, `BatchMVP` halts in $T \le 8\rho^3 / \alpha^2$
rounds at an empirically $\alpha$-approximately $q$-quantile multicalibrated model. -/
theorem batchMVP_sample_complexity {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (hn : batchMVPSampleBound α ρ (Fintype.card ι) δ ≤ (n : ℝ)) :
    let 𝒮 := μ𝒳 ⊗ₘ κ𝒮
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S : Fin n → 𝒳 × ℝ |
        ∃ T : ℕ, (T : ℝ) ≤ 8 * ρ ^ 3 / α ^ 2 ∧
          IsApproxQuantileMulticalibrated (empiricalScoreMeasure S) q α g
            (batchMVPRun (empiricalScoreMeasure S) m q α g f T)} := by
  obtain ⟨Good, _, hGood_prob, hGood_spec⟩ :=
    batchMVP_sample_complexity_good_event μ𝒳 κ𝒮 hcont hL hg hq0 hq1 hα hm hm_eq hf hδ hn
  exact hGood_prob.trans (measureReal_mono_any fun S hS ↦ hGood_spec S hS)

/-- End-to-end PAC conformal prediction-set guarantee combining Theorem 4.2, Theorem 4.1
(`T + 1`-indexed), and Claim 3.1 (`approxQuantileMulticalibrated_predictionSet_bound`): when
$n \ge \mathrm{batchMVPSampleBound}(\alpha, \rho, |\mathcal{G}|, \delta / 2)$, with probability at
least $1 - \delta$ over $D \sim (\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}})^n$,
`BatchMVP` halts within $T \le 8\rho^3 / \alpha^2$ rounds and achieves out-of-sample
$\alpha''$-approximate $q$-quantile multicalibration and conditional prediction-set coverage error
at most $\sqrt{\alpha'' / \mathcal{S}(x \in B(f_T, v, g_i))}$ with
$\alpha'' = \mathrm{batchMVPAlphaPrime}(\alpha, \rho, |\mathcal{G}|, n, T + 1, \delta / 2)$. -/
theorem batchMVP_sample_complexity_predictionSet
    {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Fintype ι] [Nonempty ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {ρ : ℝ} (hL : IsLipschitzScoreKernel (scoreKernel κ𝒴 s) ρ)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) (hm_eq : (m : ℝ) = ρ ^ 2 / (2 * α)) {f : 𝒳 → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (hn : batchMVPSampleBound α ρ (Fintype.card ι) (δ / 2) ≤ (n : ℝ)) :
    let 𝒮 := μ𝒳 ⊗ₘ scoreKernel κ𝒴 s
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      {D : Fin n → 𝒳 × 𝒴 |
        ∃ T : ℕ, (T : ℝ) ≤ 8 * ρ ^ 3 / α ^ 2 ∧
          let fT := batchMVPRun (empiricalScoreMeasure (scoreSample s D)) m q α g f T
          IsApproxQuantileMulticalibrated (empiricalScoreMeasure (scoreSample s D)) q α g fT ∧
          IsApproxQuantileMulticalibrated 𝒮 q
            (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T + 1) (δ / 2)) g fT ∧
          ∀ (i : ι) (v : ℝ),
            0 < 𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ) →
            |((μ𝒳 ⊗ₘ κ𝒴)[|levelGroupSet fT v (g i) ×ˢ Set.univ]).real
                {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s fT z.1} - q| ≤
              Real.sqrt (batchMVPAlphaPrime α ρ (Fintype.card ι) n (T + 1) (δ / 2)) /
                Real.sqrt (𝒮.real (levelGroupSet fT v (g i) ×ˢ Set.univ))} := by
  intro 𝒮
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  have hδhalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨Good₁, hGood₁_meas, hGood₁_prob, hGood₁_spec⟩ :=
    batchMVP_sample_complexity_good_event μ𝒳 (scoreKernel κ𝒴 s) hcont hL hg hq0 hq1 hα hm hm_eq
      hf hδhalf hn
  obtain ⟨Good₂, hGood₂_meas, hGood₂_prob, hGood₂_spec⟩ :=
    batchMVP_alpha_prime_uniform_event 𝒮 (n := n) hm hq0 hq1 hα hm_eq hg hf hδhalf
  have hGood_prob : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real (Good₁ ∩ Good₂) := by
    have hprob := probReal_inter_ge_of_compl hGood₁_meas hGood₂_meas hGood₁_prob hGood₂_prob
    rwa [add_halves] at hprob
  have hpre_prob : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      ((scoreSample s) ⁻¹' (Good₁ ∩ Good₂)) := by
    rw [Measure.real, ← Measure.map_apply (measurable_scoreSample hs)
        (hGood₁_meas.inter hGood₂_meas), map_scoreSample_pi μ𝒳 κ𝒴 hs n]
    exact hGood_prob
  refine hpre_prob.trans (measureReal_mono_any fun D hD ↦ ?_)
  rcases hGood₁_spec (scoreSample s D) hD.1 with ⟨T, hT_le, hT_emp⟩
  have hT_pop := hGood₂_spec (scoreSample s D) hD.2 (T + 1) (Nat.succ_pos T) _
    (mvpModelFinset_subset_succ m g (mvpInitModel m f) T
      (batchMVPRun_mem_mvpModelFinset _ m q α g f T)) hT_emp
  exact ⟨T, hT_le, hT_emp, hT_pop, fun i v hpos ↦ approxQuantileMulticalibrated_predictionSet_bound
    μ𝒳 κ𝒴 hs hg (measurable_batchMVPRun _ m q α hg hf T)
    ((unitGrid m).finite_toSet.subset (batchMVPRun_range_subset_unitGrid _ m q α g f T))
    hT_pop i v hpos⟩

end BatchMVPSampleComplexitySection

end Papers.arxiv_2209_15145

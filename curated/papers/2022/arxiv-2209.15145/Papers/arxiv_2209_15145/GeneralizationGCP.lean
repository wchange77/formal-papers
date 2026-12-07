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
public import Papers.arxiv_2209_15145.Concentration
public import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Out-of-Sample Generalization for `BatchGCP`

This module formalizes Appendix D.3 (covering $\varepsilon$-nets for Euclidean balls and
out-of-sample group-conditional coverage guarantees for `BatchGCP`) from *Batch Multivalid
Conformal Prediction* (`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.exists_euclidean_closedBall_epsNet`,
  `Papers.arxiv_2209_15145.exists_euclidean_closedBall_nat_epsNet`: finite $\varepsilon$-nets
  of cardinality at most $(1 + 2 B / \varepsilon)^{|\iota|}$ covering the closed Euclidean ball
  of radius $B$.
* `Papers.arxiv_2209_15145.gcpGenAlphaPrime`: out-of-sample excess parameter
  $\alpha'(\rho, b, q', d, n, \delta)$ for `BatchGCP`.
* `Papers.arxiv_2209_15145.gcpThresholdClass`,
  `Papers.arxiv_2209_15145.hasVCDimLe_gcpThresholdClass`: rational-parameterized `BatchGCP`
  group-sublevel family and its VC dimension upper bound $|\iota|$.
* `Papers.arxiv_2209_15145.ae_card_gcp_eq_le`,
  `Papers.arxiv_2209_15145.empirical_gcp_kkt_bounds`: almost-sure empirical tie-count bound
  ($\le |\iota|$) across all $\lambda \in \mathbb{R}^\iota$ and empirical KKT quantile
  inequalities for any empirical `BatchGCP` minimizer.
* `Papers.arxiv_2209_15145.batchGCP_generalization_score_event`,
  `Papers.arxiv_2209_15145.batchGCP_generalization_event`,
  `Papers.arxiv_2209_15145.measurableSet_batchGCP_generalization`,
  `Papers.arxiv_2209_15145.batchGCP_generalization`,
  `Papers.arxiv_2209_15145.batchGCP_generalization_predictionSet`: high-probability
  ($1 - \delta$) out-of-sample group-conditional score and conformal prediction-set coverage
  guarantees for empirical `BatchGCP`.

## Source correspondence

* Lemma D.9 (`main.tex`, lines 1228--1251):
  `exists_euclidean_closedBall_epsNet`, `exists_euclidean_closedBall_nat_epsNet`.
* Theorem D.8 (`app:BatchGCP_generalization`, `main.tex`, lines 1210--1217):
  `gcpGenAlphaPrime`, `batchGCP_generalization_score_event`, `batchGCP_generalization_event`,
  `batchGCP_generalization`, `batchGCP_generalization_predictionSet`.

## Formalization Notes

* In the proof of Theorem D.8 (`main.tex`, lines 1221, 1223, 1266, and 1273), the intermediate
  pinball-loss Hoeffding and Lipschitz-net steps omit a $\sqrt{|\mathcal{G}|}$ factor in
  $\max_x |\hat{f}(x; \lambda) - f(x)| \le \sqrt{|\mathcal{G}|} \|\lambda\|_2$, and the final
  step assumes uniform convergence of empirical pinball risk directly over the net. Here we prove
  the full statement of Theorem D.8 cleanly under standard Lean axioms via VC uniform convergence
  of `gcpThresholdClass`, almost-sure empirical tie counting (`ae_card_gcp_eq_le`), empirical KKT
  inequalities (`empirical_gcp_kkt_bounds`), and Hoeffding concentration on group frequencies.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Euclidean $\varepsilon$-nets on closed balls -/

section EuclideanNets

/-- For any finite index type $\iota$, radius $B \ge 0$, and scale $\varepsilon > 0$, there
exists a finite $\varepsilon$-net $R$ in the closed ball of radius $B$ in $\mathbb{R}^\iota$
of cardinality at most $(1 + 2 B / \varepsilon)^{|\iota|}$. -/
theorem exists_euclidean_closedBall_epsNet {ι : Type*} [Fintype ι] {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ R : Finset (EuclideanSpace ℝ ι),
      (R.card : ℝ) ≤ (1 + 2 * B / ε) ^ Fintype.card ι ∧
      (∀ lam' ∈ R, ‖lam'‖ ≤ B) ∧
      ∀ lam : EuclideanSpace ℝ ι, ‖lam‖ ≤ B → ∃ lam' ∈ R, ‖lam - lam'‖ ≤ ε := by
  have hεnn : (⟨ε, hε.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ hε.ne' (congrArg Subtype.val h)
  rcases TauCeti.exists_finset_isCover_of_subset_closedBall
      (x := (0 : EuclideanSpace ℝ ι)) (r := (⟨B, hB⟩ : ℝ≥0)) (ε := (⟨ε, hε.le⟩ : ℝ≥0))
      hεnn Set.Subset.rfl with
    ⟨R, hR_sub, hR_cov, hR_card⟩
  have hR_card' : (R.card : ℝ) ≤ (1 + 2 * B / ε) ^ Fintype.card ι := by
    rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)]
    exact hR_card
  have hR_sub' : (R : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 B := hR_sub
  refine ⟨R, hR_card', ?_, ?_⟩
  · intro lam' hlam'
    simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub' hlam'
  · intro lam hlam
    have hmem : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hlam
    have hcov : lam ∈ ⋃ y ∈ (R : Set (EuclideanSpace ℝ ι)), Metric.closedBall y ε :=
      Metric.isCover_iff_subset_iUnion_closedBall.mp hR_cov hmem
    simpa [Set.mem_iUnion, exists_prop, Metric.mem_closedBall, dist_eq_norm] using hcov

/-- Natural-number radius specialization of `exists_euclidean_closedBall_epsNet`. -/
theorem exists_euclidean_closedBall_nat_epsNet {ι : Type*} [Fintype ι] (B : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : Finset (EuclideanSpace ℝ ι),
      (R.card : ℝ) ≤ (1 + 2 * (B : ℝ) / ε) ^ Fintype.card ι ∧
      (∀ lam' ∈ R, ‖lam'‖ ≤ (B : ℝ)) ∧
      ∀ lam : EuclideanSpace ℝ ι, ‖lam‖ ≤ (B : ℝ) → ∃ lam' ∈ R, ‖lam - lam'‖ ≤ ε :=
  exists_euclidean_closedBall_epsNet (Nat.cast_nonneg B) hε

end EuclideanNets

/-! ### `BatchGCP` generalization parameter and Lipschitz score CDF -/

section AlphaPrimeAndContinuity

/-- Out-of-sample excess error scale $\alpha'(\rho, b, q', d, n, \delta)$ for `BatchGCP`. -/
noncomputable def gcpGenAlphaPrime (ρ : ℝ) (b : ℕ) (q' : ℝ) (d n : ℕ) (δ : ℝ) : ℝ :=
  24 * ρ * (b : ℝ) * q' *
    √((Real.log (Real.pi ^ 2 * ((b : ℝ) ^ 2) / (3 * δ)) +
      (d : ℝ) * Real.log (1 + 2 * (n : ℝ))) / (2 * (n : ℝ)))

/-- Definitional expansion of `gcpGenAlphaPrime`. -/
theorem gcpGenAlphaPrime_def (ρ : ℝ) (b : ℕ) (q' : ℝ) (d n : ℕ) (δ : ℝ) :
    gcpGenAlphaPrime ρ b q' d n δ =
      24 * ρ * (b : ℝ) * q' *
        √((Real.log (Real.pi ^ 2 * ((b : ℝ) ^ 2) / (3 * δ)) +
          (d : ℝ) * Real.log (1 + 2 * (n : ℝ))) / (2 * (n : ℝ))) := by
  rfl

private lemma compProd_real_sublevel_inter_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳] (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮]
    {u : 𝒳 → ℝ} (hu : Measurable u) {B : Set 𝒳} (hB : MeasurableSet B) :
    (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ u p.1 ∧ p.1 ∈ B} =
      ∫ x, B.indicator (fun x ↦ (κ𝒮 x).real (Set.Iic (u x))) x ∂μ𝒳 := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ u p.1 ∧ p.1 ∈ B} :=
    (measurableSet_le measurable_snd (hu.comp measurable_fst)).inter (hB.preimage measurable_fst)
  have hm : Measurable
      (fun x : 𝒳 ↦ κ𝒮 x (Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 ≤ u p.1 ∧ p.1 ∈ B})) :=
    Kernel.measurable_kernel_prodMk_left hE
  rw [Measure.real, Measure.compProd_apply hE,
    ← integral_toReal hm.aemeasurable (Eventually.of_forall fun x ↦ measure_lt_top (κ𝒮 x) _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ B
  · have hpre : Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 ≤ u p.1 ∧ p.1 ∈ B} = Set.Iic (u x) := by
      ext s; simp [hx]
    simp [hx, hpre, Measure.real]
  · have hpre : Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 ≤ u p.1 ∧ p.1 ∈ B} = ∅ := by
      ext s; simp [hx]
    simp [hx, hpre]

private lemma integrable_indicator_condCDF {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳] (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮]
    {u : 𝒳 → ℝ} (hu : Measurable u) {B : Set 𝒳} (hB : MeasurableSet B) :
    Integrable (fun x : 𝒳 ↦ B.indicator (fun x ↦ (κ𝒮 x).real (Set.Iic (u x))) x) μ𝒳 := by
  have hm : Measurable (fun x : 𝒳 ↦ (κ𝒮 x).real (Set.Iic (u x))) :=
    ENNReal.measurable_toReal.comp
      (Kernel.measurable_kernel_prodMk_left
        (measurableSet_le measurable_snd (hu.comp measurable_fst)))
  refine Integrable.of_mem_Icc 0 1 (hm.indicator hB).aemeasurable
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ B
  · simp [hx, measureReal_nonneg, measureReal_le_one]
  · simp [hx]

private lemma abs_gcpScoreCDF_sub_le_sum {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {B : Set 𝒳} (hB : MeasurableSet B) (lam₁ lam₂ : EuclideanSpace ℝ ι) :
    |(μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam₁ p.1 ∧ p.1 ∈ B} -
        (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam₂ p.1 ∧ p.1 ∈ B}| ≤
      ρ * ∑ i : ι, |lam₁ i - lam₂ i| := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  have hm₁ := measurable_gcpModel hf hg lam₁
  have hm₂ := measurable_gcpModel hf hg lam₂
  rw [compProd_real_sublevel_inter_eq_integral μ𝒳 κ𝒮 hm₁ hB,
    compProd_real_sublevel_inter_eq_integral μ𝒳 κ𝒮 hm₂ hB,
    ← integral_sub (integrable_indicator_condCDF μ𝒳 κ𝒮 hm₁ hB)
      (integrable_indicator_condCDF μ𝒳 κ𝒮 hm₂ hB)]
  have hnorm_le := norm_integral_le_integral_norm
    (fun x : 𝒳 ↦ B.indicator (fun y ↦ (κ𝒮 y).real (Set.Iic (gcpModel f g lam₁ y))) x -
      B.indicator (fun y ↦ (κ𝒮 y).real (Set.Iic (gcpModel f g lam₂ y))) x) (μ := μ𝒳)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans (le_trans (integral_mono
    ((integrable_indicator_condCDF μ𝒳 κ𝒮 hm₁ hB).sub
      (integrable_indicator_condCDF μ𝒳 κ𝒮 hm₂ hB)).norm
    (integrable_const (ρ * ∑ i : ι, |lam₁ i - lam₂ i|)) fun x ↦ ?_) (by simp))
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx]
    let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
    have hdiff_mod :
        |gcpModel f g lam₁ x - gcpModel f g lam₂ x| ≤ ∑ i : ι, |lam₁ i - lam₂ i| := by
      rw [gcpModel_apply, gcpModel_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← sub_mul, abs_mul]
      by_cases hxi : x ∈ g i <;> simp [hxi]
    have hcdf_mono : ∀ {a b : ℝ}, a ≤ b →
        (κ𝒮 x).real (Set.Iic b) - (κ𝒮 x).real (Set.Iic a) ≤ ρ * (b - a) := fun hab ↦
      isLipschitzCondScore_all_real (hcont.supp_Icc x) (isLipschitzScoreKernel_iff.mp hL x) hab
    have hcdf_diff :
        |(κ𝒮 x).real (Set.Iic (gcpModel f g lam₁ x)) -
          (κ𝒮 x).real (Set.Iic (gcpModel f g lam₂ x))| ≤
        ρ * |gcpModel f g lam₁ x - gcpModel f g lam₂ x| := by
      rcases le_total (gcpModel f g lam₁ x) (gcpModel f g lam₂ x) with hle | hle
      · have hm : (κ𝒮 x).real (Set.Iic (gcpModel f g lam₁ x)) ≤
            (κ𝒮 x).real (Set.Iic (gcpModel f g lam₂ x)) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr hle) (measure_ne_top _ _)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hcdf_mono hle
      · have hm : (κ𝒮 x).real (Set.Iic (gcpModel f g lam₂ x)) ≤
            (κ𝒮 x).real (Set.Iic (gcpModel f g lam₁ x)) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr hle) (measure_ne_top _ _)
        rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hcdf_mono hle
    exact hcdf_diff.trans (mul_le_mul_of_nonneg_left hdiff_mod hρ0)
  · simp only [Set.indicator_of_notMem hx, sub_self, abs_zero]
    exact mul_nonneg hρ0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- For any $\rho$-Lipschitz continuous unit-interval score kernel and measurable region $B$,
the map $\lambda \mapsto (\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})
(\{(x, s) \mid s \le \hat{f}(x; \lambda) \land x \in B\})$ is continuous on
$\mathbb{R}^\iota$. -/
theorem continuous_gcpScoreCDF {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {B : Set 𝒳} (hB : MeasurableSet B) :
    Continuous fun lam : EuclideanSpace ℝ ι ↦
      (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ B} := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  let K : ℝ := ρ * (Fintype.card ι : ℝ)
  rw [Metric.continuous_iff]
  intro lam ε hε
  refine ⟨ε / (K + 1), div_pos hε (by positivity), fun lam' hdist ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm] at *
  have hsum_le : ∑ i : ι, |lam' i - lam i| ≤ (Fintype.card ι : ℝ) * ‖lam' - lam‖ := by
    calc ∑ i : ι, |lam' i - lam i|
        ≤ ∑ _ : ι, ‖lam' - lam‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (lam' - lam) i
      _ = (Fintype.card ι : ℝ) * ‖lam' - lam‖ := by simp
  calc |(μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam' p.1 ∧ p.1 ∈ B} -
        (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ B}|
      ≤ ρ * ∑ i : ι, |lam' i - lam i| :=
        abs_gcpScoreCDF_sub_le_sum μ𝒳 hcont hL hf hg hB lam' lam
    _ ≤ K * ‖lam' - lam‖ := by
        simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left hsum_le hρ0
    _ ≤ (K + 1) * ‖lam' - lam‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end AlphaPrimeAndContinuity

/-! ### VC dimension of rational-parameterized `BatchGCP` group sublevels -/

section GCPVCBound

/-- The rational-parameterized family of group-restricted score sublevel sets
$\{(x, s) \mid x \in g_{i_0} \land s \le \hat{f}(x; \lambda)\}$ for
$\lambda \in \mathbb{Q}^\iota$. -/
def gcpThresholdClass {𝒳 ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (i₀ : ι) :
    Set (Set (𝒳 × ℝ)) :=
  Set.range fun lam : ι → ℚ ↦
    {p : 𝒳 × ℝ | p.1 ∈ g i₀ ∧ p.2 ≤ gcpModel f g (WithLp.toLp 2 (fun i ↦ (lam i : ℝ))) p.1}

/-- Definitional expansion of `gcpThresholdClass`. -/
theorem gcpThresholdClass_def {𝒳 ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (i₀ : ι) :
    gcpThresholdClass f g i₀ =
      Set.range fun lam : ι → ℚ ↦
        {p : 𝒳 × ℝ |
          p.1 ∈ g i₀ ∧ p.2 ≤ gcpModel f g (WithLp.toLp 2 (fun i ↦ (lam i : ℝ))) p.1} := by
  rfl

/-- Membership characterization for `gcpThresholdClass`. -/
@[simp]
theorem mem_gcpThresholdClass_iff {𝒳 ι : Type*} [Fintype ι] {f : 𝒳 → ℝ}
    {g : ι → Set 𝒳} {i₀ : ι} {C : Set (𝒳 × ℝ)} :
    C ∈ gcpThresholdClass f g i₀ ↔
      ∃ lam : ι → ℚ,
        {p : 𝒳 × ℝ |
          p.1 ∈ g i₀ ∧ p.2 ≤ gcpModel f g (WithLp.toLp 2 (fun i ↦ (lam i : ℝ))) p.1} = C := by
  rfl

private lemma gcpThresholdClass_countable {𝒳 ι : Type*} [Fintype ι]
    (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (i₀ : ι) :
    (gcpThresholdClass f g i₀).Countable :=
  Set.countable_range _

private lemma measurableSet_of_mem_gcpThresholdClass {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    [Fintype ι] {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {i₀ : ι} {C : Set (𝒳 × ℝ)} (hC : C ∈ gcpThresholdClass f g i₀) :
    MeasurableSet C := by
  rcases mem_gcpThresholdClass_iff.mp hC with ⟨lam, rfl⟩
  exact ((hg i₀).preimage measurable_fst).inter
    (measurableSet_le measurable_snd ((measurable_gcpModel hf hg _).comp measurable_fst))

/-- The group-restricted `BatchGCP` threshold family `gcpThresholdClass f g i₀` has VC dimension
at most $|\iota|$. -/
theorem hasVCDimLe_gcpThresholdClass {𝒳 ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳)
    (i₀ : ι) :
    HasVCDimLe (gcpThresholdClass f g i₀) (Fintype.card ι) := by
  rw [hasVCDimLe_iff]
  intro S hS hshat
  have hall_gi₀ : ∀ p ∈ S, p.1 ∈ g i₀ := by
    obtain ⟨C, hC, hSC⟩ := hshat (Set.Subset.rfl : (S : Set (𝒳 × ℝ)) ⊆ S)
    rcases mem_gcpThresholdClass_iff.mp hC with ⟨lam, rfl⟩
    intro p hp
    exact (hSC.symm ▸ Finset.mem_coe.mpr hp).2.1
  let T : (↥S → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c i ↦ ∑ p : ↥S, c p * (g i).indicator (1 : 𝒳 → ℝ) p.1.1
      map_add' := fun c₁ c₂ ↦ by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      map_smul' := fun r c ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring }
  have hfin_lt : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (↥S → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, hS]; exact Nat.lt_succ_self _
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hTc : ∀ i : ι, ∑ p : ↥S, c p * (g i).indicator (1 : 𝒳 → ℝ) p.1.1 = 0 := fun i ↦
    congrFun (LinearMap.mem_ker.mp hc_mem : T c = 0) i
  have hsum_c : ∑ p : ↥S, c p = 0 := by
    simpa [hall_gi₀ _ (Subtype.coe_prop _)] using hTc i₀
  have hsep_sign : ∀ c' : ↥S → ℝ,
      (∀ i : ι, ∑ p : ↥S, c' p * (g i).indicator (1 : 𝒳 → ℝ) p.1.1 = 0) →
      (∃ p₁ : ↥S, c' p₁ < 0) → 0 < ∑ p : ↥S, c' p * (f p.1.1 - p.1.2) := by
    intro c' hc' ⟨p₁, hp₁⟩
    let Apos : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | ∃ hp : p ∈ S, 0 < c' ⟨p, hp⟩}
    obtain ⟨Cpos, hCpos, hSCpos⟩ := hshat (fun _ ⟨hp, _⟩ ↦ Finset.mem_coe.mpr hp : Apos ⊆ S)
    rcases mem_gcpThresholdClass_iff.mp hCpos with ⟨lamPos, rfl⟩
    let lamR : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (lamPos i : ℝ))
    have hinv : ∑ p : ↥S, c' p * (gcpModel f g lamR p.1.1 - p.1.2) =
        ∑ p : ↥S, c' p * (f p.1.1 - p.1.2) := by
      have hpt : ∀ p : ↥S, c' p * (gcpModel f g lamR p.1.1 - p.1.2) =
          c' p * (f p.1.1 - p.1.2) +
            ∑ i : ι, (lamPos i : ℝ) * (c' p * (g i).indicator (1 : 𝒳 → ℝ) p.1.1) := by
        intro p; rw [gcpModel_apply]; simp only [lamR]
        rw [show f p.1.1 + (∑ i : ι, (lamPos i : ℝ) * (g i).indicator 1 p.1.1) - p.1.2 =
          (f p.1.1 - p.1.2) + ∑ i : ι, (lamPos i : ℝ) * (g i).indicator 1 p.1.1 by ring,
          mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      have hvan : ∑ i : ι, ∑ p : ↥S,
          (lamPos i : ℝ) * (c' p * (g i).indicator (1 : 𝒳 → ℝ) p.1.1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hc' i, mul_zero]
      rw [hvan, add_zero]
    rw [← hinv]
    have hnot_lt : ∀ p : ↥S, c' p < 0 → gcpModel f g lamR p.1.1 < p.1.2 := by
      intro p hcp
      have hp_not : p.1 ∉ Apos := fun ⟨hp', hc''⟩ ↦ by
        have : (⟨p.1, hp'⟩ : ↥S) = p := Subtype.ext rfl
        rw [this] at hc''; linarith
      have hp_notC : p.1 ∉ {q : 𝒳 × ℝ | q.1 ∈ g i₀ ∧ q.2 ≤ gcpModel f g lamR q.1} := fun hC ↦
        hp_not (hSCpos ▸ ⟨Finset.mem_coe.mpr p.2, hC⟩)
      by_contra hle; push Not at hle; exact hp_notC ⟨hall_gi₀ p.1 p.2, hle⟩
    have hterm_nn : ∀ p : ↥S, 0 ≤ c' p * (gcpModel f g lamR p.1.1 - p.1.2) := by
      intro p
      rcases lt_trichotomy (c' p) 0 with hlt | heq | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos hlt.le (sub_nonpos.mpr (hnot_lt p hlt).le)
      · simp [heq]
      · have hp_inA : p.1 ∈ Apos := ⟨p.2, hgt⟩
        have hp_inC : p.1 ∈ (S : Set (𝒳 × ℝ)) ∩
            {q : 𝒳 × ℝ | q.1 ∈ g i₀ ∧ q.2 ≤ gcpModel f g lamR q.1} :=
          hSCpos.symm ▸ hp_inA
        exact mul_nonneg hgt.le (sub_nonneg.mpr hp_inC.2.2)
    exact lt_of_lt_of_le (mul_pos_of_neg_of_neg hp₁ (sub_neg.mpr (hnot_lt p₁ hp₁)))
      (Finset.single_le_sum (fun p _ ↦ hterm_nn p) (Finset.mem_univ p₁))
  have hex_neg : ∃ p₁ : ↥S, c p₁ < 0 := by
    by_contra hall; push Not at hall
    exact hc_ne (funext fun p ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hall q).mp hsum_c p (Finset.mem_univ p))
  have hex_pos : ∃ p₂ : ↥S, -c p₂ < 0 := by
    by_contra hall; push Not at hall
    have hsum_neg : ∑ p : ↥S, -c p = 0 := by rw [Finset.sum_neg_distrib, hsum_c, neg_zero]
    exact hc_ne (funext fun p ↦ neg_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hall q).mp hsum_neg p (Finset.mem_univ p)))
  have hgt := hsep_sign c hTc hex_neg
  have hlt := hsep_sign (-c) (fun i ↦ by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hTc i, neg_zero]) hex_pos
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hlt
  linarith

end GCPVCBound

/-! ### Empirical tie counting and KKT optimality bounds -/

section EmpiricalTieAndKKT

private lemma exists_measurable_null_card_gcp_eq_gt {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f) (g : ι → Set 𝒳) (n : ℕ) :
    ∃ N : Set (Fin n → 𝒳 × ℝ),
      MeasurableSet N ∧
      (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒮) N = 0 ∧
      ∀ S ∉ N, ∀ lam : EuclideanSpace ℝ ι,
        (Finset.univ.filter fun k : Fin n ↦ (S k).2 = gcpModel f g lam (S k).1).card ≤
          Fintype.card ι := by
  classical
  cases n with
  | zero => exact ⟨∅, MeasurableSet.empty, measure_empty, fun _ _ _ ↦ by simp⟩
  | succ m =>
      let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
      let Pn : Measure (Fin (m + 1) → 𝒳 × ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ 𝒮
      let d : ℕ := Fintype.card ι
      let IndexSet : Type _ :=
        Σ (I : {I : Finset (Fin (m + 1)) // I.card = d + 1}), (↥I.1 → ι → Bool)
      have hbad_pair : ∀ (I : {I : Finset (Fin (m + 1)) // I.card = d + 1})
          (M : ↥I.1 → ι → Bool),
          ∃ N₀ : Set (Fin (m + 1) → 𝒳 × ℝ),
            MeasurableSet N₀ ∧ Pn N₀ = 0 ∧
            ∀ S : Fin (m + 1) → 𝒳 × ℝ,
              (∀ k : ↥I.1, ∀ i : ι, decide ((S k.1).1 ∈ g i) = M k i) →
              (∃ lam : EuclideanSpace ℝ ι,
                ∀ k : ↥I.1, (S k.1).2 = gcpModel f g lam (S k.1).1) →
              S ∈ N₀ := by
        intro I M
        let A : (↥I.1 → ℝ) →ₗ[ℝ] (ι → ℝ) :=
          { toFun := fun c i ↦ ∑ k : ↥I.1, c k * (if M k i then (1 : ℝ) else 0)
            map_add' := fun c₁ c₂ ↦ by
              ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            map_smul' := fun r c ↦ by
              ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring }
        have hfin_lt : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (↥I.1 → ℝ) := by
          rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, I.2]
          exact Nat.lt_succ_self d
        have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
        obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        have hAc : ∀ i : ι, ∑ k : ↥I.1, c k * (if M k i then (1 : ℝ) else 0) = 0 := fun i ↦
          congrFun (LinearMap.mem_ker.mp hc_mem : A c = 0) i
        have hex_nz : ∃ k₀ : ↥I.1, c k₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hc_ne (funext hall)
        rcases hex_nz with ⟨k₀, hk₀⟩
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒳 × ℝ) k₀.1
        let jOf : ∀ k : ↥I.1, k ≠ k₀ → Fin m := fun k hne ↦
          (Fin.exists_succAbove_eq (Subtype.coe_ne_coe.mpr hne)).choose
        have hjOf : ∀ (k : ↥I.1) (hne : k ≠ k₀), k₀.1.succAbove (jOf k hne) = k.1 :=
          fun k hne ↦ (Fin.exists_succAbove_eq (Subtype.coe_ne_coe.mpr hne)).choose_spec
        let offS : (Fin m → 𝒳 × ℝ) → ℝ := fun S' ↦
          (c k₀)⁻¹ *
            ((∑ k ∈ Finset.univ.erase k₀,
                if hne : k = k₀ then 0 else c k * f (S' (jOf k hne)).1) -
              ∑ k ∈ Finset.univ.erase k₀,
                if hne : k = k₀ then 0 else c k * (S' (jOf k hne)).2)
        have hoffS_meas : Measurable offS := by
          refine measurable_const.mul (Measurable.sub ?_ ?_)
          · refine Finset.measurable_sum _ fun k _ ↦ ?_
            by_cases hne : k = k₀
            · simp [hne]
            · rw [show (fun S' : Fin m → 𝒳 × ℝ ↦
                  if h : k = k₀ then (0 : ℝ) else c k * f (S' (jOf k h)).1) =
                  fun S' ↦ c k * f (S' (jOf k hne)).1 from funext fun S' ↦ dite_eq_right hne]
              exact measurable_const.mul
                (hf.comp (measurable_fst.comp (measurable_pi_apply (jOf k hne))))
          · refine Finset.measurable_sum _ fun k _ ↦ ?_
            by_cases hne : k = k₀
            · simp [hne]
            · rw [show (fun S' : Fin m → 𝒳 × ℝ ↦
                  if h : k = k₀ then (0 : ℝ) else c k * (S' (jOf k h)).2) =
                  fun S' ↦ c k * (S' (jOf k hne)).2 from funext fun S' ↦ dite_eq_right hne]
              exact measurable_const.mul (measurable_snd.comp (measurable_pi_apply (jOf k hne)))
        let Target : Set ((𝒳 × ℝ) × (Fin m → 𝒳 × ℝ)) := {z | z.1.2 = f z.1.1 + offS z.2}
        have hTarget_meas : MeasurableSet Target :=
          measurableSet_eq_fun (measurable_snd.comp measurable_fst)
            ((hf.comp (measurable_fst.comp measurable_fst)).add (hoffS_meas.comp measurable_snd))
        refine ⟨e ⁻¹' Target, hTarget_meas.preimage e.measurable, ?_, ?_⟩
        · have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝒮) k₀.1
          change Pn (e ⁻¹' Target) = 0
          rw [hmp.measure_preimage hTarget_meas.nullMeasurableSet,
            Measure.prod_apply_symm hTarget_meas]
          have hslice : ∀ S' : Fin m → 𝒳 × ℝ,
              𝒮 ((fun p₀ : 𝒳 × ℝ ↦ (p₀, S')) ⁻¹' Target) = 0 := fun S' ↦
            nullSingleton_fiber_compProd μ𝒳 hcont (hf.add_const (offS S'))
          simp_rw [hslice]; simp
        · intro S hM ⟨lam, hlam⟩
          have hsum_eq : ∑ k : ↥I.1, c k * (S k.1).2 = ∑ k : ↥I.1, c k * f (S k.1).1 := by
            have hpt : ∀ k : ↥I.1, c k * (S k.1).2 = c k * f (S k.1).1 +
                ∑ i : ι, lam i * (c k * (if M k i then (1 : ℝ) else 0)) := by
              intro k; rw [hlam k, gcpModel_apply]
              have hind : ∀ i : ι,
                  (g i).indicator (1 : 𝒳 → ℝ) (S k.1).1 = if M k i then 1 else 0 := fun i ↦ by
                by_cases hmem : (S k.1).1 ∈ g i
                · have hMi : M k i = true := by simpa [hmem] using (hM k i).symm
                  simp [hmem, hMi]
                · have hMi : M k i = false := by simpa [hmem] using (hM k i).symm
                  simp [hmem, hMi]
              simp_rw [hind, mul_add, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
            simp_rw [hpt, Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            have hvan : ∑ i : ι, ∑ k : ↥I.1,
                lam i * (c k * (if M k i then (1 : ℝ) else 0)) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hAc i, mul_zero]
            rw [hvan, add_zero]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hsum_eq
          have hmul : c k₀ * (S k₀.1).2 = c k₀ * f (S k₀.1).1 +
              ((∑ k ∈ Finset.univ.erase k₀, c k * f (S k.1).1) -
                ∑ k ∈ Finset.univ.erase k₀, c k * (S k.1).2) := by linarith
          have hsolve : (S k₀.1).2 = f (S k₀.1).1 + (c k₀)⁻¹ *
              ((∑ k ∈ Finset.univ.erase k₀, c k * f (S k.1).1) -
                ∑ k ∈ Finset.univ.erase k₀, c k * (S k.1).2) := by
            calc (S k₀.1).2 = (c k₀)⁻¹ * (c k₀ * (S k₀.1).2) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hk₀, one_mul]
              _ = _ := by rw [hmul, mul_add, ← mul_assoc, inv_mul_cancel₀ hk₀, one_mul]
          have heval : ∀ (k : ↥I.1) (hne : k ≠ k₀), (e S).2 (jOf k hne) = S k.1 := by
            intro k hne; change S (k₀.1.succAbove (jOf k hne)) = S k.1; rw [hjOf k hne]
          have hcongr1 : (∑ k ∈ Finset.univ.erase k₀, c k * f (S k.1).1) =
              ∑ k ∈ Finset.univ.erase k₀,
                if hne : k = k₀ then 0 else c k * f ((e S).2 (jOf k hne)).1 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hne := Finset.ne_of_mem_erase hk
              rw [dite_eq_right hne, heval k hne]
          have hcongr2 : (∑ k ∈ Finset.univ.erase k₀, c k * (S k.1).2) =
              ∑ k ∈ Finset.univ.erase k₀,
                if hne : k = k₀ then 0 else c k * ((e S).2 (jOf k hne)).2 :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hne := Finset.ne_of_mem_erase hk
              rw [dite_eq_right hne, heval k hne]
          simp only [Set.mem_preimage, Target, Set.mem_ofPred_eq, offS]
          change (S k₀.1).2 = f (S k₀.1).1 + _
          rw [← hcongr1, ← hcongr2]
          exact hsolve
      choose Nof hNof_meas hNof_null hNof_cover using hbad_pair
      refine ⟨⋃ p : IndexSet, Nof p.1 p.2, MeasurableSet.iUnion fun p ↦ hNof_meas p.1 p.2,
        measure_iUnion_null fun p ↦ hNof_null p.1 p.2, fun S hS_not lam ↦ ?_⟩
      by_contra! hgt
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      exact hS_not (Set.mem_iUnion.mpr ⟨⟨⟨I, hI_card⟩, fun k i ↦ decide ((S k.1).1 ∈ g i)⟩,
        hNof_cover ⟨I, hI_card⟩ _ S (fun _ _ ↦ rfl)
          ⟨lam, fun k ↦ (Finset.mem_filter.mp (hI_sub k.2)).2⟩⟩)

/-- Almost surely under $(\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})^{\otimes n}$, for
every $\lambda \in \mathbb{R}^\iota$ simultaneously, at most $|\iota|$ sample points satisfy
$s_k = \hat{f}(x_k; \lambda)$. -/
theorem ae_card_gcp_eq_le {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f) (g : ι → Set 𝒳) (n : ℕ) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒮),
      ∀ lam : EuclideanSpace ℝ ι,
        (Finset.univ.filter fun k : Fin n ↦ (S k).2 = gcpModel f g lam (S k).1).card ≤
          Fintype.card ι := by
  obtain ⟨N, _, hN_null, hN_cov⟩ :=
    exists_measurable_null_card_gcp_eq_gt μ𝒳 κ𝒮 hcont hf g n
  rw [ae_iff]
  refine measure_mono_null (fun S hS ↦ ?_) hN_null
  by_contra hnot
  exact hS (hN_cov S hnot)

/-- Empirical KKT optimality bounds for any empirical `BatchGCP` solution $\lambda^*_D$: for
every group $i \in \iota$, the empirical group-conditional CDF lies between $q$ minus the
empirical tie probability and $q$ (with weak upper and strict lower inequalities). -/
theorem empirical_gcp_kkt_bounds {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    {n : ℕ} [NeZero n] (S : Fin n → 𝒳 × ℝ) (q : ℝ)
    {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {lamStarD : EuclideanSpace ℝ ι}
    (hsol : IsBatchGCPSolution (empiricalScoreMeasure S) q f g lamStarD) (i : ι) :
    q * (empiricalScoreMeasure S).real (g i ×ˢ (Set.univ : Set ℝ)) ≤
        (empiricalScoreMeasure S).real
          {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} ∧
      (empiricalScoreMeasure S).real
          {p : 𝒳 × ℝ | p.2 < gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} ≤
        q * (empiricalScoreMeasure S).real (g i ×ˢ (Set.univ : Set ℝ)) ∧
      |(empiricalScoreMeasure S).real
          {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} -
          q * (empiricalScoreMeasure S).real (g i ×ˢ (Set.univ : Set ℝ))| ≤
        (empiricalScoreMeasure S).real
          {p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} := by
  classical
  let emp : Measure (𝒳 × ℝ) := empiricalScoreMeasure S
  let fHat : 𝒳 → ℝ := gcpModel f g lamStarD
  have hfHat_meas : Measurable fHat := measurable_gcpModel hf hg lamStarD
  let E_le : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 ≤ fHat p.1 ∧ p.1 ∈ g i}
  let E_lt : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 < fHat p.1 ∧ p.1 ∈ g i}
  let E_eq : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 = fHat p.1 ∧ p.1 ∈ g i}
  let G_i : Set (𝒳 × ℝ) := g i ×ˢ (Set.univ : Set ℝ)
  have hE_le_meas : MeasurableSet E_le :=
    (measurableSet_le measurable_snd (hfHat_meas.comp measurable_fst)).inter
      ((hg i).preimage measurable_fst)
  have hE_lt_meas : MeasurableSet E_lt :=
    (measurableSet_lt measurable_snd (hfHat_meas.comp measurable_fst)).inter
      ((hg i).preimage measurable_fst)
  have hE_eq_meas : MeasurableSet E_eq :=
    (measurableSet_eq_fun measurable_snd (hfHat_meas.comp measurable_fst)).inter
      ((hg i).preimage measurable_fst)
  have hG_i_meas : MeasurableSet G_i := (hg i).prod MeasurableSet.univ
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let gaps : Finset ℝ :=
    (Finset.univ.image fun k : Fin n ↦ |fHat (S k).1 - (S k).2|).filter fun r ↦ 0 < r
  let h : ℝ := if hne : gaps.Nonempty then (gaps.min' hne) / 2 else 1
  have hh_pos : 0 < h := by
    dsimp [h]; split_ifs with hne
    · exact half_pos (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2
    · exact zero_lt_one
  have hh_lt : ∀ k : Fin n, fHat (S k).1 ≠ (S k).2 → h < |fHat (S k).1 - (S k).2| := by
    intro k hne_val
    have hmem : |fHat (S k).1 - (S k).2| ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr hne_val)⟩
    dsimp [h]
    split_ifs with hne
    · have hmin_le := Finset.min'_le _ _ hmem
      have hmin_pos := (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2
      linarith
    · exact absurd ⟨_, hmem⟩ hne
  have hpert_le : ∀ Δ : ℝ, 0 ≤ ∑ k : Fin n,
      (ProbabilityTheory.pinballLoss q (S k).2 (patchModel fHat (g i) Δ (S k).1) -
        ProbabilityTheory.pinballLoss q (S k).2 (fHat (S k).1)) := by
    intro Δ
    have hopt := isBatchGCPSolution_iff.mp hsol (lamStarD + EuclideanSpace.single i Δ)
    rw [← gcpModel_update_coord f g lamStarD i Δ,
      pinballRisk_empiricalScoreMeasure S q hfHat_meas,
      pinballRisk_empiricalScoreMeasure S q (measurable_patchModel hfHat_meas (hg i) Δ)] at hopt
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hopt (inv_pos.mpr hnr_pos))
  have hright : q * emp.real G_i ≤ emp.real E_le := by
    have h0 := hpert_le h
    have hpt : ∀ k : Fin n,
        ProbabilityTheory.pinballLoss q (S k).2 (patchModel fHat (g i) h (S k).1) -
          ProbabilityTheory.pinballLoss q (S k).2 (fHat (S k).1) =
        h * (E_le.indicator (1 : 𝒳 × ℝ → ℝ) (S k) - q * G_i.indicator (1 : 𝒳 × ℝ → ℝ) (S k)) := by
      intro k
      by_cases hxi : (S k).1 ∈ g i
      · rw [patchModel_of_mem hxi]
        by_cases hle : (S k).2 ≤ fHat (S k).1
        · rw [ProbabilityTheory.pinballLoss_eq_ite, ProbabilityTheory.pinballLoss_eq_ite,
            ite_eq_left (by linarith), Set.indicator_of_mem (show S k ∈ E_le from ⟨hle, hxi⟩),
            Set.indicator_of_mem (show S k ∈ G_i from ⟨hxi, trivial⟩)]
          split_ifs with hlt'
          · simp only [Pi.one_apply, mul_one]; ring
          · have hse : (S k).2 = fHat (S k).1 := le_antisymm hle (not_lt.mp hlt')
            simp only [hse, Pi.one_apply, mul_one]; ring
        · have hlt : fHat (S k).1 < (S k).2 := lt_of_not_ge hle
          have hgap := hh_lt k hlt.ne
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
          rw [ProbabilityTheory.pinballLoss_eq_ite, ProbabilityTheory.pinballLoss_eq_ite,
            ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hlt.le),
            Set.indicator_of_notMem (show S k ∉ E_le from fun hp ↦ hle hp.1),
            Set.indicator_of_mem (show S k ∈ G_i from ⟨hxi, trivial⟩)]
          simp only [Pi.one_apply, mul_one, zero_sub]; ring
      · rw [patchModel_of_not_mem hxi, sub_self,
          Set.indicator_of_notMem (show S k ∉ E_le from fun hp ↦ hxi hp.2),
          Set.indicator_of_notMem (show S k ∉ G_i from fun hp ↦ hxi hp.1)]
        ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    have hmul_nn := mul_nonneg (inv_nonneg.mpr hnr_pos.le) (nonneg_of_mul_nonneg_right h0 hh_pos)
    rw [mul_sub, mul_left_comm, ← empiricalScoreMeasure_apply_real S hE_le_meas,
      ← empiricalScoreMeasure_apply_real S hG_i_meas] at hmul_nn
    exact sub_nonneg.mp hmul_nn
  have hleft : emp.real E_lt ≤ q * emp.real G_i := by
    have h0 := hpert_le (-h)
    have hpt : ∀ k : Fin n,
        ProbabilityTheory.pinballLoss q (S k).2 (patchModel fHat (g i) (-h) (S k).1) -
          ProbabilityTheory.pinballLoss q (S k).2 (fHat (S k).1) =
        h * (q * G_i.indicator (1 : 𝒳 × ℝ → ℝ) (S k) - E_lt.indicator (1 : 𝒳 × ℝ → ℝ) (S k)) := by
      intro k
      by_cases hxi : (S k).1 ∈ g i
      · rw [patchModel_of_mem hxi]
        by_cases hlt : (S k).2 < fHat (S k).1
        · have hgap := hh_lt k hlt.ne'
          rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
          rw [ProbabilityTheory.pinballLoss_eq_ite, ProbabilityTheory.pinballLoss_eq_ite,
            ite_eq_left (by linarith), ite_eq_left hlt,
            Set.indicator_of_mem (show S k ∈ E_lt from ⟨hlt, hxi⟩),
            Set.indicator_of_mem (show S k ∈ G_i from ⟨hxi, trivial⟩)]
          simp only [Pi.one_apply, mul_one]; ring
        · have hle : fHat (S k).1 ≤ (S k).2 := not_lt.mp hlt
          rw [ProbabilityTheory.pinballLoss_eq_ite, ite_eq_right (by linarith),
            Set.indicator_of_notMem (show S k ∉ E_lt from fun hp ↦ hlt hp.1),
            Set.indicator_of_mem (show S k ∈ G_i from ⟨hxi, trivial⟩)]
          simp only [Pi.one_apply, mul_one, sub_zero]
          rcases hle.eq_or_lt with heq | hlt_s
          · rw [heq, ProbabilityTheory.pinballLoss_self]; ring
          · rw [ProbabilityTheory.pinballLoss_eq_ite, ite_eq_right (not_lt.mpr hlt_s.le)]; ring
      · rw [patchModel_of_not_mem hxi, sub_self,
          Set.indicator_of_notMem (show S k ∉ E_lt from fun hp ↦ hxi hp.2),
          Set.indicator_of_notMem (show S k ∉ G_i from fun hp ↦ hxi hp.1)]
        ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    have hmul_nn := mul_nonneg (inv_nonneg.mpr hnr_pos.le) (nonneg_of_mul_nonneg_right h0 hh_pos)
    rw [mul_sub, mul_left_comm, ← empiricalScoreMeasure_apply_real S hG_i_meas,
      ← empiricalScoreMeasure_apply_real S hE_lt_meas] at hmul_nn
    exact sub_nonneg.mp hmul_nn
  have heq_split : emp.real E_le = emp.real E_lt + emp.real E_eq := by
    have hunion : E_le = E_lt ∪ E_eq := by
      ext p
      simp only [E_le, E_lt, E_eq, Set.mem_ofPred_eq, Set.mem_union, le_iff_lt_or_eq]
      tauto
    have hdisj : Disjoint E_lt E_eq := Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hp₁.1.ne hp₂.1
    rw [hunion, Measure.real, measure_union hdisj hE_eq_meas,
      ENNReal.toReal_add (measure_ne_top emp E_lt) (measure_ne_top emp E_eq)]
    rfl
  refine ⟨hright, hleft, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hright)]
  linarith

end EmpiricalTieAndKKT

/-! ### Rational approximation and Theorem D.8 out-of-sample `BatchGCP` guarantees -/

section BatchGCPGeneralization

private lemma exists_rat_approx_gcpModel {𝒳 ι : Type*} [Fintype ι] {n : ℕ}
    (S : Fin n → 𝒳 × ℝ) (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (lam : EuclideanSpace ℝ ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lamQ : ι → ℚ,
      (∀ i : ι, |(lamQ i : ℝ) - lam i| < ε) ∧
      ∀ k : Fin n,
        (S k).2 ≤ gcpModel f g lam (S k).1 ↔
          (S k).2 ≤ gcpModel f g (WithLp.toLp 2 (fun i ↦ (lamQ i : ℝ))) (S k).1 := by
  let strictGaps : Finset ℝ :=
    (Finset.univ.image fun k : Fin n ↦ (S k).2 - gcpModel f g lam (S k).1).filter fun r ↦ 0 < r
  let δ_gap : ℝ := if hne : strictGaps.Nonempty then strictGaps.min' hne else 1
  have hδ_gap_pos : 0 < δ_gap := by
    dsimp [δ_gap]; split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem strictGaps hne)).2
    · exact zero_lt_one
  let η : ℝ := min ε (δ_gap / ((Fintype.card ι : ℝ) + 1))
  have hη_pos : 0 < η := lt_min hε (div_pos hδ_gap_pos (by positivity))
  choose lamQ hlamQ_lo hlamQ_hi using
    fun i : ι ↦ exists_rat_btwn (lt_add_of_pos_right (lam i) hη_pos)
  let lamR : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (lamQ i : ℝ))
  refine ⟨lamQ, fun i ↦ ?_, fun k ↦ ?_⟩
  · have h1 : 0 < (lamQ i : ℝ) - lam i := sub_pos.mpr (hlamQ_lo i)
    have h2 : (lamQ i : ℝ) - lam i < ε :=
      (sub_lt_iff_lt_add'.mpr (hlamQ_hi i)).trans_le (min_le_left _ _)
    rwa [abs_of_pos h1]
  · constructor
    · intro hle
      refine hle.trans ?_
      rw [gcpModel_apply, gcpModel_apply]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hxi : (S k).1 ∈ g i
      · simp [hxi, (hlamQ_lo i).le]
      · simp [hxi]
    · intro hle
      by_contra hnot
      push Not at hnot
      have hmem : (S k).2 - gcpModel f g lam (S k).1 ∈ strictGaps :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, sub_pos.mpr hnot⟩
      have hgap_le : δ_gap ≤ (S k).2 - gcpModel f g lam (S k).1 := by
        dsimp [δ_gap]
        split_ifs with hne
        · exact Finset.min'_le _ _ hmem
        · exact absurd ⟨_, hmem⟩ hne
      have hsum_lt :
          ∑ i : ι, (lamR i * (g i).indicator (1 : 𝒳 → ℝ) (S k).1 -
            lam i * (g i).indicator (1 : 𝒳 → ℝ) (S k).1) ≤ (Fintype.card ι : ℝ) * η := by
        calc ∑ i : ι, (lamR i * (g i).indicator (1 : 𝒳 → ℝ) (S k).1 -
                lam i * (g i).indicator (1 : 𝒳 → ℝ) (S k).1)
            ≤ ∑ _ : ι, η := Finset.sum_le_sum fun i _ ↦ by
              rw [← sub_mul]
              by_cases hxi : (S k).1 ∈ g i
              · simp only [Set.indicator_of_mem hxi, Pi.one_apply, mul_one, lamR]
                linarith [hlamQ_hi i]
              · simp only [Set.indicator_of_notMem hxi, mul_zero]; exact hη_pos.le
          _ = (Fintype.card ι : ℝ) * η := by simp
      have hpos_den : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
      have hmul_lt : (Fintype.card ι : ℝ) * η < δ_gap := by
        calc (Fintype.card ι : ℝ) * η
            ≤ (Fintype.card ι : ℝ) * (δ_gap / ((Fintype.card ι : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
          _ < ((Fintype.card ι : ℝ) + 1) * (δ_gap / ((Fintype.card ι : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hδ_gap_pos hpos_den)
          _ = δ_gap := mul_div_cancel₀ δ_gap hpos_den.ne'
      have hdiff_lt : gcpModel f g lamR (S k).1 - gcpModel f g lam (S k).1 < δ_gap := by
        rw [gcpModel_apply, gcpModel_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact hsum_lt.trans_lt hmul_lt
      linarith

private lemma uniform_score_discrepancy_of_vc_good {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {n : ℕ} [NeZero n]
    {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {S : Fin n → 𝒳 × ℝ} {i : ι} {ε_vc : ℝ}
    (hvc_good : empiricalSupDiscrepancy (μ𝒳 ⊗ₘ κ𝒮)
      (indicatorClass (gcpThresholdClass f g i)) S ≤ ε_vc)
    (lam : EuclideanSpace ℝ ι) :
    |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ g i} -
        (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ g i}| ≤
      ε_vc := by
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  let scale : ℝ := ρ * ((Fintype.card ι : ℝ) + 1)
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity
  have hint_ind : ∀ h ∈ indicatorClass (gcpThresholdClass f g i), Integrable h 𝒮 := fun h hh ↦
    Integrable.of_mem_Icc 0 1 (measurable_of_mem_indicatorClass
      (fun _ hC ↦ measurableSet_of_mem_gcpThresholdClass hf hg hC) hh).aemeasurable
      (Eventually.of_forall fun p ↦ mem_Icc_of_mem_indicatorClass hh p)
  have hbdd : BddAbove ((fun h ↦ |empiricalExpectation S h - ∫ p, h p ∂𝒮|) ''
      indicatorClass (gcpThresholdClass f g i)) :=
    bddAbove_empiricalSupDiscrepancy_of_osc 𝒮 hint_ind
      (fun _ hh a b ↦ abs_sub_le_one_of_mem_indicatorClass hh a b) S
  have happrox : ∀ m : ℕ,
      |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ g i} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ g i}| ≤
        ε_vc + (((m : ℝ) + 1)⁻¹) := by
    intro m
    let ε : ℝ := (((m : ℝ) + 1) * scale)⁻¹
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    rcases exists_rat_approx_gcpModel S f g lam hε_pos with ⟨lamQ, hlamQ_dist, hlamQ_iff⟩
    let lamR : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ (lamQ j : ℝ))
    let C : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.1 ∈ g i ∧ p.2 ≤ gcpModel f g lamR p.1}
    let E_lam : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lam p.1 ∧ p.1 ∈ g i}
    have hC_mem : C ∈ gcpThresholdClass f g i := mem_gcpThresholdClass_iff.mpr ⟨lamQ, rfl⟩
    have hC_meas : MeasurableSet C := measurableSet_of_mem_gcpThresholdClass hf hg hC_mem
    have hE_lam_meas : MeasurableSet E_lam :=
      (measurableSet_le measurable_snd
        ((measurable_gcpModel hf hg lam).comp measurable_fst)).inter
        ((hg i).preimage measurable_fst)
    have hemp_eq : (empiricalScoreMeasure S).real E_lam = (empiricalScoreMeasure S).real C := by
      rw [empiricalScoreMeasure_apply_real S hE_lam_meas,
        empiricalScoreMeasure_apply_real S hC_meas]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem_iff : S k ∈ E_lam ↔ S k ∈ C := by
        simp only [E_lam, C, Set.mem_ofPred_eq, and_comm (a := (S k).1 ∈ g i)]
        exact and_congr_left fun _ ↦ hlamQ_iff k
      by_cases hk : S k ∈ E_lam
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hmem_iff.mp hk)]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem (mt hmem_iff.mpr hk)]
    have hvc_C : |(empiricalScoreMeasure S).real C - 𝒮.real C| ≤ ε_vc := by
      have hdisc := (abs_sub_le_empiricalSupDiscrepancy hbdd
        (indicator_mem_indicatorClass hC_mem)).trans hvc_good
      have h1 : empiricalExpectation S (C.indicator (1 : 𝒳 × ℝ → ℝ)) =
          (empiricalScoreMeasure S).real C := by
        rw [empiricalExpectation_def, Fintype.card_fin,
          empiricalScoreMeasure_apply_real S hC_meas]
      rwa [h1, integral_indicator_one hC_meas] at hdisc
    have hpop_diff : |𝒮.real C - 𝒮.real E_lam| ≤ ((m : ℝ) + 1)⁻¹ := by
      have hE_lamR_eq : {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamR p.1 ∧ p.1 ∈ g i} = C := by
        ext ⟨x, s⟩; simp only [C, Set.mem_ofPred_eq, and_comm]
      have h1 := abs_gcpScoreCDF_sub_le_sum μ𝒳 hcont hL hf hg (hg i) lamR lam
      rw [hE_lamR_eq] at h1
      have hsum_le : ∑ j : ι, |lamR j - lam j| ≤ (Fintype.card ι : ℝ) * ε := by
        calc ∑ j : ι, |lamR j - lam j|
            ≤ ∑ _ : ι, ε := Finset.sum_le_sum fun j _ ↦ by
              simpa only [lamR, PiLp.toLp_apply] using (hlamQ_dist j).le
          _ = (Fintype.card ι : ℝ) * ε := by simp
      calc |𝒮.real C - 𝒮.real E_lam|
          ≤ ρ * ((Fintype.card ι : ℝ) * ε) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum_le hρ_pos.le)
        _ ≤ scale * ε := by dsimp [scale]; nlinarith [hρ_pos.le, hε_pos.le]
        _ = ((m : ℝ) + 1)⁻¹ := by dsimp [ε]; field_simp [hscale_pos.ne']
    have htri : |(empiricalScoreMeasure S).real E_lam - 𝒮.real E_lam| ≤
        |(empiricalScoreMeasure S).real C - 𝒮.real C| + |𝒮.real C - 𝒮.real E_lam| := by
      rw [hemp_eq, show (empiricalScoreMeasure S).real C - 𝒮.real E_lam =
        ((empiricalScoreMeasure S).real C - 𝒮.real C) + (𝒮.real C - 𝒮.real E_lam) by ring]
      exact abs_add_le _ _
    linarith
  have htend : Tendsto (fun m : ℕ ↦ ε_vc + (((m : ℝ) + 1)⁻¹)) atTop (𝓝 (ε_vc + 0)) :=
    (tendsto_const_nhds (x := ε_vc)).add (by
      simpa only [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0)))
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall happrox)

private lemma nat_three_mul_le_three_pow {k : ℕ} (hk : 1 ≤ k) : 3 * k ≤ 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have h3 : 3 ≤ 2 * 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
        calc 3 * (m + 1) = 3 * m + 3 := by ring
          _ ≤ 3 ^ m + 2 * 3 ^ m := add_le_add (ih hm) h3
          _ = 3 ^ (m + 1) := by ring

private lemma alphaPrime_domination_ineq {ρ q δ p : ℝ} {b d n : ℕ}
    (hρ : 1 ≤ ρ) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hp_le : p ≤ 1) (hp_gt : gcpGenAlphaPrime ρ b (max q (1 - q)) d n δ < p) :
    (2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
        √(Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ))) +
        √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ))) +
        (d : ℝ) / (n : ℝ)) / p ≤
      √(gcpGenAlphaPrime ρ b (max q (1 - q)) d n δ / p) := by
  let q' : ℝ := max q (1 - q)
  let α' : ℝ := gcpGenAlphaPrime ρ b q' d n δ
  have hq'_ge : (1 / 2 : ℝ) ≤ q' := by
    dsimp [q']; linarith [le_max_left q (1 - q), le_max_right q (1 - q)]
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbr_ge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdr_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnr_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnum9 : (9 : ℝ) < Real.pi ^ 2 * (b : ℝ) ^ 2 := by
    have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    nlinarith [hpi_gt]
  have hA_gt3 : (3 : ℝ) < Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ) := by
    calc (3 : ℝ) = (9 : ℝ) / 3 := by norm_num
      _ < Real.pi ^ 2 * (b : ℝ) ^ 2 / 3 := div_lt_div_of_pos_right hnum9 (by norm_num)
      _ < Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hB_ge3 : (3 : ℝ) ≤ 1 + 2 * (n : ℝ) := by linarith
  let L : ℝ := Real.log (Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) +
    (d : ℝ) * Real.log (1 + 2 * (n : ℝ))
  have hlogA_pos : 0 < Real.log (Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) :=
    Real.log_pos (by linarith)
  have hlogB_ge1 : 1 ≤ Real.log (1 + 2 * (n : ℝ)) := by
    have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 + 2 * (n : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (hexp_lt3.le.trans hB_ge3)
  have hL_pos : 0 < L := by
    have : 0 ≤ (d : ℝ) * Real.log (1 + 2 * (n : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg d) (zero_le_one.trans hlogB_ge1)
    dsimp [L]; linarith
  let S_root : ℝ := √(L / (2 * (n : ℝ)))
  have hS_pos : 0 < S_root := Real.sqrt_pos.mpr (by positivity)
  have hα'_eq : α' = 24 * ρ * (b : ℝ) * q' * S_root := by
    dsimp [α', gcpGenAlphaPrime, S_root, L]
  have h12S_le_α' : 12 * S_root ≤ α' := by
    rw [hα'_eq]
    have hrb : 1 ≤ ρ * (b : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right (by nlinarith) hS_pos.le
  have hp_pos : 0 < p :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) hS_pos.le) (h12S_le_α'.trans_lt hp_gt)
  have hS_lt : S_root < 1 / 12 := by linarith [hp_gt.trans_le hp_le]
  have hvc_le : 2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) ≤
      4 * S_root := by
    have hsum_le : (d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 ≤ L := by
      have hlog_n : Real.log ((n : ℝ) + 1) ≤ Real.log (1 + 2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_2 : Real.log 2 ≤ Real.log (Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have := mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg d)
      dsimp [L]; linarith
    have harg_eq : 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ) =
        4 * (((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (2 * (n : ℝ))) := by
      field_simp [hnr_pos.ne']; ring
    rw [harg_eq, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← mul_assoc,
      show (2 : ℝ) * 2 = 4 by norm_num, show (2 ^ 2 : ℝ) = 4 by norm_num]
    dsimp [S_root]
    gcongr
  have h4d_le_L : Real.log (4 * (d : ℝ) / δ) ≤ L := by
    have hpow_ge : 3 * (d : ℝ) ≤ (1 + 2 * (n : ℝ)) ^ d := by
      have hnat : (3 * d : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast nat_three_mul_le_three_pow hd
      exact hnat.trans (by gcongr)
    have hprod_le : 4 * (d : ℝ) / δ ≤
        (Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) * (1 + 2 * (n : ℝ)) ^ d := by
      calc 4 * (d : ℝ) / δ ≤ 9 * (d : ℝ) / δ := div_le_div_of_nonneg_right (by linarith) hδ0.le
        _ = (3 / δ) * (3 * (d : ℝ)) := by ring
        _ ≤ (Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) * (1 + 2 * (n : ℝ)) ^ d := by
            refine mul_le_mul ?_ hpow_ge (by positivity) (by positivity)
            rw [div_le_div_iff₀ hδ0 (by positivity)]
            nlinarith [hnum9, hδ0]
    have hlog_eq :
        Real.log ((Real.pi ^ 2 * (b : ℝ) ^ 2 / (3 * δ)) * (1 + 2 * (n : ℝ)) ^ d) = L := by
      rw [Real.log_mul (by positivity) (pow_ne_zero d (by positivity)), Real.log_pow]
    exact (Real.log_le_log (by positivity) hprod_le).trans_eq hlog_eq
  have h2d_le_L : Real.log (2 * (d : ℝ) / δ) ≤ L :=
    (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hδ0.le)).trans h4d_le_L
  have hgrp_le2 : √(Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ))) ≤ S_root :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h2d_le_L (by positivity))
  have hgrp_le4 : √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ))) ≤ S_root :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h4d_le_L (by positivity))
  have hd_div_n_le : (d : ℝ) / (n : ℝ) ≤ (1 / 6) * S_root := by
    have hd_le_L : (d : ℝ) ≤ L := by
      have : (d : ℝ) ≤ (d : ℝ) * Real.log (1 + 2 * (n : ℝ)) := by nlinarith
      dsimp [L]; linarith
    calc (d : ℝ) / (n : ℝ) = 2 * ((d : ℝ) / (2 * (n : ℝ))) := by field_simp [hnr_pos.ne']
      _ ≤ 2 * (L / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd_le_L (by positivity))
            (by norm_num)
      _ = 2 * S_root ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = (2 * S_root) * S_root := by ring
      _ ≤ (2 * (1 / 12)) * S_root := mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
      _ = (1 / 6) * S_root := by ring
  have hnum_le :
      2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
        √(Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ))) +
        √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ))) + (d : ℝ) / (n : ℝ) ≤
      (37 / 72) * α' := by
    calc _ ≤ 4 * S_root + S_root + S_root + (1 / 6) * S_root := by linarith
      _ = (37 / 6) * S_root := by ring
      _ ≤ (37 / 6) * (α' / 12) := by linarith
      _ = (37 / 72) * α' := by ring
  have hratio_lt1 : α' / p < 1 := (div_lt_one hp_pos).mpr hp_gt
  have hratio_nn : 0 ≤ α' / p := div_nonneg (by linarith) hp_pos.le
  have hratio_le_sqrt : α' / p ≤ √(α' / p) := by
    nth_rw 1 [← Real.sqrt_sq hratio_nn]
    exact Real.sqrt_le_sqrt (by nlinarith [hratio_lt1, hratio_nn])
  calc _ ≤ ((37 / 72) * α') / p := div_le_div_of_nonneg_right hnum_le hp_pos.le
    _ = (37 / 72) * (α' / p) := by ring
    _ ≤ (37 / 72) * √(α' / p) := mul_le_mul_of_nonneg_left hratio_le_sqrt (by norm_num)
    _ ≤ 1 * √(α' / p) := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    _ = √(α' / p) := one_mul _

/-- Score-level out-of-sample generalization event for `BatchGCP` (Theorem D.8): under a
$\rho$-Lipschitz continuous unit-interval score kernel $\kappa_{\mathcal{S}}$, with probability
at least $1 - \delta$ over i.i.d. samples $S \sim (\mu_{\mathcal{X}} \otimes_m
\kappa_{\mathcal{S}})^{\otimes n}$, every pair of population and empirical `BatchGCP` solutions
$(\lambda^*, \lambda^*_D)$ achieves group-conditional score coverage error at most
$\sqrt{\alpha' / \mu_{\mathcal{X}}(g_i)}$ on all positive-measure groups $g_i$. -/
theorem batchGCP_generalization_score_event {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {n : ℕ} [NeZero n] {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ κ𝒮))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) :
    ∃ Good : Set (Fin n → 𝒳 × ℝ),
      MeasurableSet Good ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒮).real Good ∧
      ∀ S ∈ Good, ∀ lamStar lamStarD : EuclideanSpace ℝ ι,
        IsBatchGCPSolution (μ𝒳 ⊗ₘ κ𝒮) q f g lamStar →
        IsBatchGCPSolution (empiricalScoreMeasure S) q f g lamStarD →
        ∀ i : ι, μ𝒳 (g i) ≠ 0 →
          |((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
              {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} - q| ≤
            √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD‖))
              (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i)) := by
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  let Pn : Measure (Fin n → 𝒳 × ℝ) := Measure.pi fun _ : Fin n ↦ 𝒮
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ hS ↦ False.elim hS⟩
    simpa [Measure.real] using sub_nonpos.mpr hδ1
  · rcases isEmpty_or_nonempty ι with hemp | _
    · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun _ _ _ _ _ _ i ↦ hemp.elim i⟩
      simp [probReal_univ]; linarith
    · let d : ℕ := Fintype.card ι
      have hd_pos : 1 ≤ d := Fintype.card_pos
      have hn_pos : 1 ≤ n := NeZero.pos n
      have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hdr_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hρ1 : 1 ≤ ρ := one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL
      obtain ⟨NullTie, hNullTie_meas, hNullTie_null, hNullTie_cov⟩ :=
        exists_measurable_null_card_gcp_eq_gt μ𝒳 κ𝒮 hcont hf g n
      let t_vc : ℝ := √(Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ)))
      let radVC : ℝ :=
        2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) + t_vc
      let radGrp : ℝ := √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ)))
      let BadVC : ι → Set (Fin n → 𝒳 × ℝ) := fun i ↦
        {S | radVC ≤ empiricalSupDiscrepancy 𝒮 (indicatorClass (gcpThresholdClass f g i)) S}
      let BadGrp : ι → Set (Fin n → 𝒳 × ℝ) := fun i ↦
        {S | |(empiricalScoreMeasure S).real (g i ×ˢ Set.univ) - 𝒮.real (g i ×ˢ Set.univ)| ≤
          radGrp}ᶜ
      have hBadVC_meas : ∀ i : ι, MeasurableSet (BadVC i) := fun i ↦
        measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy 𝒮
          (gcpThresholdClass_countable f g i).indicatorClass
          fun _ hh ↦ measurable_of_mem_indicatorClass
            (fun _ hC ↦ measurableSet_of_mem_gcpThresholdClass hf hg hC) hh)
      have hBadGrp_meas : ∀ i : ι, MeasurableSet (BadGrp i) := fun i ↦ by
        have hG_i : MeasurableSet (g i ×ˢ (Set.univ : Set ℝ)) := (hg i).prod MeasurableSet.univ
        have heq : (fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real (g i ×ˢ Set.univ)) =
            fun S ↦ ((n : ℝ))⁻¹ *
              ∑ k : Fin n, (g i ×ˢ (Set.univ : Set ℝ)).indicator (1 : 𝒳 × ℝ → ℝ) (S k) := by
          ext S; exact empiricalScoreMeasure_apply_real S hG_i
        have hm_emp : Measurable
            (fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real (g i ×ˢ Set.univ)) := by
          rw [heq]
          exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
            (measurable_const.indicator hG_i).comp (measurable_pi_apply k))
        exact (measurableSet_le
          (continuous_abs.measurable.comp (hm_emp.sub measurable_const)) measurable_const).compl
      have hBadVC_prob : ∀ i : ι, Pn.real (BadVC i) ≤ δ / (2 * (d : ℝ)) := fun i ↦ by
        have ht_vc_nn : 0 ≤ t_vc := Real.sqrt_nonneg _
        have hvc :=
          HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le
            (hvc := hasVCDimLe_gcpThresholdClass f g i) 𝒮 hn_pos
            (gcpThresholdClass_countable f g i)
            (fun _ hC ↦ measurableSet_of_mem_gcpThresholdClass hf hg hC) ht_vc_nn
        have harg_nn : 0 ≤ Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ)) :=
          div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))) (by positivity)
        have hexp_eq : Real.exp (-2 * (n : ℝ) * t_vc ^ 2) = δ / (2 * (d : ℝ)) := by
          dsimp [t_vc]; rw [Real.sq_sqrt harg_nn, show -2 * (n : ℝ) *
            (Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ))) = -Real.log (2 * (d : ℝ) / δ) by
            field_simp [hnr_pos.ne'], Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact hvc.trans_eq hexp_eq
      have hBadGrp_prob : ∀ i : ι, Pn.real (BadGrp i) ≤ δ / (2 * (d : ℝ)) := fun i ↦ by
        let G_i : Set (𝒳 × ℝ) := g i ×ˢ (Set.univ : Set ℝ)
        have hG_i : MeasurableSet G_i := (hg i).prod MeasurableSet.univ
        let h_ind : 𝒳 × ℝ → ℝ := G_i.indicator (1 : 𝒳 × ℝ → ℝ)
        have hh_mem : ∀ᵐ p ∂𝒮, h_ind p ∈ Set.Icc (0 : ℝ) 1 :=
          Eventually.of_forall fun p ↦ by by_cases hp : p ∈ G_i <;> simp [h_ind, hp]
        have hδ'_le2 : δ / (2 * (d : ℝ)) ≤ 2 := by
          calc δ / (2 * (d : ℝ)) ≤ 1 / (2 * 1) := by gcongr
            _ ≤ 2 := by norm_num
        have hhoeff := empirical_mean_hoeffding_compl_le 𝒮 (n := n)
          (measurable_const.indicator hG_i) zero_le_one hh_mem (by positivity) hδ'_le2
        have hset_eq : BadGrp i = {S : Fin n → 𝒳 × ℝ |
            |((n : ℝ))⁻¹ * (∑ k : Fin n, h_ind (S k)) - ∫ p, h_ind p ∂𝒮| ≤
              (1 - 0) * √(Real.log (2 / (δ / (2 * (d : ℝ)))) / (2 * (n : ℝ)))}ᶜ := by
          ext S
          simp only [BadGrp, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, one_mul]
          rw [(empiricalScoreMeasure_apply_real S hG_i).symm, integral_indicator_one hG_i,
            show 2 / (δ / (2 * (d : ℝ))) = 4 * (d : ℝ) / δ by
              field_simp [hδ0.ne', hdr_pos.ne']; ring]
        rwa [hset_eq]
      let Bad : Set (Fin n → 𝒳 × ℝ) := NullTie ∪ (⋃ i : ι, BadVC i) ∪ (⋃ i : ι, BadGrp i)
      have hBad_meas : MeasurableSet Bad :=
        (hNullTie_meas.union (MeasurableSet.iUnion hBadVC_meas)).union
          (MeasurableSet.iUnion hBadGrp_meas)
      have hBad_prob : Pn.real Bad ≤ δ := by
        have h1 : Pn.real Bad ≤
            Pn.real NullTie + Pn.real (⋃ i : ι, BadVC i) + Pn.real (⋃ i : ι, BadGrp i) := by
          have hsub1 : Pn Bad ≤ Pn NullTie + Pn (⋃ i : ι, BadVC i) + Pn (⋃ i : ι, BadGrp i) :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
          simp only [Measure.real]
          rw [← ENNReal.toReal_add (measure_ne_top Pn NullTie) (measure_ne_top Pn _),
            ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top Pn NullTie,
              measure_ne_top Pn _⟩) (measure_ne_top Pn _)]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨measure_ne_top Pn NullTie, measure_ne_top Pn _⟩, measure_ne_top Pn _⟩) hsub1
        have hNull_real : Pn.real NullTie = 0 := by
          rw [Measure.real, hNullTie_null, ENNReal.toReal_zero]
        have hiU : ∀ F : ι → Set (Fin n → 𝒳 × ℝ),
            Pn.real (⋃ i : ι, F i) ≤ ∑ i : ι, Pn.real (F i) := fun F ↦ by
          have hle := measure_iUnion_fintype_le Pn F
          simp_rw [Measure.real]
          rw [← ENNReal.toReal_sum fun i _ ↦ measure_ne_top Pn (F i)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top Pn (F i)) hle
        have hsum_vc : ∑ i : ι, Pn.real (BadVC i) ≤ δ / 2 :=
          (Finset.sum_le_sum fun i _ ↦ hBadVC_prob i).trans_eq (by
            simp [d]; field_simp [hdr_pos.ne'])
        have hsum_grp : ∑ i : ι, Pn.real (BadGrp i) ≤ δ / 2 :=
          (Finset.sum_le_sum fun i _ ↦ hBadGrp_prob i).trans_eq (by
            simp [d]; field_simp [hdr_pos.ne'])
        linarith [hiU BadVC, hiU BadGrp]
      refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
      · have hle : Pn Bad ≤ 1 := (measure_mono (Set.subset_univ Bad)).trans_eq measure_univ
        have hcompl : Pn.real Badᶜ = 1 - Pn.real Bad := by
          rw [Measure.real, Measure.real, measure_compl hBad_meas (measure_ne_top Pn Bad),
            measure_univ, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]
        linarith
      · intro S hS lamStar lamStarD hsol_pop hsol_emp i hgi0
        have hS_notNull : S ∉ NullTie := fun h ↦ hS (Or.inl (Or.inl h))
        have hS_vc : empiricalSupDiscrepancy 𝒮 (indicatorClass (gcpThresholdClass f g i)) S ≤
            radVC := le_of_not_ge fun h ↦ hS (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)))
        have hS_grp :
            |(empiricalScoreMeasure S).real (g i ×ˢ Set.univ) - 𝒮.real (g i ×ˢ Set.univ)| ≤
              radGrp := by
          have hnot : S ∉ BadGrp i := fun h ↦ hS (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
          simpa [BadGrp] using hnot
        let b : ℕ := Nat.ceil (max ‖lamStar‖ ‖lamStarD‖)
        let α' : ℝ := gcpGenAlphaPrime ρ b (max q (1 - q)) d n δ
        let p : ℝ := μ𝒳.real (g i)
        have hp_pos : 0 < p := ENNReal.toReal_pos hgi0 (measure_ne_top μ𝒳 _)
        have hp_le1 : p ≤ 1 := measureReal_le_one
        have hp_eq : 𝒮.real (g i ×ˢ Set.univ) = p := compProd_real_prod_univ μ𝒳 κ𝒮 (hg i)
        rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
        · have hmax_le0 : max ‖lamStar‖ ‖lamStarD‖ ≤ 0 := Nat.ceil_eq_zero.mp hb0
          have hlamStar0 : lamStar = 0 :=
            norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax_le0) (norm_nonneg _))
          have hlamStarD0 : lamStarD = 0 :=
            norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax_le0) (norm_nonneg _))
          have hsol_D : IsBatchGCPSolution 𝒮 q f g lamStarD := by rwa [hlamStarD0, ← hlamStar0]
          have hcov :=
            (batchGCP_group_conditional_score_coverage μ𝒳 κ𝒮 hcont hf hf_int hg hsol_D).1 i hgi0
          rw [hcov, sub_self, abs_zero]
          exact Real.sqrt_nonneg _
        · rcases le_or_gt p α' with hp_le_α | hp_gt_α
          · have hS_ne0 : 𝒮 (g i ×ˢ Set.univ) ≠ 0 := by rwa [compProd_prod_univ μ𝒳 κ𝒮 (hg i)]
            let _ : IsProbabilityMeasure (𝒮[|g i ×ˢ Set.univ]) := cond_isProbabilityMeasure hS_ne0
            have h0 : (0 : ℝ) ≤ (𝒮[|g i ×ˢ Set.univ]).real
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} := measureReal_nonneg
            have h1 : (𝒮[|g i ×ˢ Set.univ]).real
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} ≤ 1 := measureReal_le_one
            have hcond_le1 : |(𝒮[|g i ×ˢ Set.univ]).real
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} - q| ≤ 1 :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            exact hcond_le1.trans (Real.one_le_sqrt.mpr ((one_le_div hp_pos).mpr hp_le_α))
          · have hinter : (g i ×ˢ (Set.univ : Set ℝ)) ∩
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} =
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} := by
              ext ⟨x, s⟩; simp [and_comm]
            have hmul_cond :
                (𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} * p =
                  𝒮.real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} := by
              rw [← hp_eq, ← hinter]
              have hmul := ProbabilityTheory.cond_mul_eq_inter ((hg i).prod MeasurableSet.univ)
                {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} 𝒮
              simp only [Measure.real]; rw [← ENNReal.toReal_mul, hmul]
            have hcond_eq := eq_div_of_mul_eq hp_pos.ne' hmul_cond
            have hvc_lamD := uniform_score_discrepancy_of_vc_good μ𝒳 hcont hL hf hg hS_vc lamStarD
            have hkkt := (empirical_gcp_kkt_bounds S q hf hg hsol_emp i).2.2
            have htie_le_dn :
                (empiricalScoreMeasure S).real
                    {p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} ≤
                  (d : ℝ) / (n : ℝ) := by
              have hEeq_meas : MeasurableSet
                  {p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i} :=
                (measurableSet_eq_fun measurable_snd
                  ((measurable_gcpModel hf hg lamStarD).comp measurable_fst)).inter
                  ((hg i).preimage measurable_fst)
              rw [empiricalScoreMeasure_apply_real S hEeq_meas]
              have hle_ind :
                  (∑ k : Fin n, ({p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧
                    p.1 ∈ g i}).indicator (1 : 𝒳 × ℝ → ℝ) (S k)) ≤
                  ∑ k : Fin n,
                    if (S k).2 = gcpModel f g lamStarD (S k).1 then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                by_cases hmem : S k ∈ {p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i}
                · have hk : (S k).2 = gcpModel f g lamStarD (S k).1 := hmem.1
                  rw [Set.indicator_of_mem hmem, Pi.one_apply, ite_eq_left hk]
                · rw [Set.indicator_of_notMem hmem]
                  split_ifs <;> norm_num
              have hsum_le : (∑ k : Fin n, ({p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧
                  p.1 ∈ g i}).indicator (1 : 𝒳 × ℝ → ℝ) (S k)) ≤ (d : ℝ) := by
                calc (∑ k : Fin n, ({p : 𝒳 × ℝ | p.2 = gcpModel f g lamStarD p.1 ∧
                      p.1 ∈ g i}).indicator (1 : 𝒳 × ℝ → ℝ) (S k))
                    ≤ ∑ k : Fin n,
                        if (S k).2 = gcpModel f g lamStarD (S k).1 then (1 : ℝ) else 0 := hle_ind
                  _ = ((Finset.univ.filter fun k : Fin n ↦
                        (S k).2 = gcpModel f g lamStarD (S k).1).card : ℝ) := by
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  _ ≤ (d : ℝ) := by exact_mod_cast hNullTie_cov S hS_notNull lamStarD
              calc ((n : ℝ))⁻¹ * _ ≤ ((n : ℝ))⁻¹ * (d : ℝ) :=
                    mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnr_pos.le)
                _ = (d : ℝ) / (n : ℝ) := inv_mul_eq_div _ _
            set sE := 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i}
            set eE := (empiricalScoreMeasure S).real
              {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1 ∧ p.1 ∈ g i}
            set eG := (empiricalScoreMeasure S).real (g i ×ˢ Set.univ)
            have htri : |sE - q * p| ≤ |sE - eE| + |eE - q * eG| + |q * (eG - p)| := by
              rw [show sE - q * p = (sE - eE) + (eE - q * eG) + q * (eG - p) by ring]
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            have hq_err : |q * (eG - p)| ≤ radGrp := by
              rw [abs_mul, abs_of_nonneg hq0]
              calc q * |eG - p| ≤ 1 * |eG - p| := mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
                _ = |eG - p| := one_mul _
                _ ≤ radGrp := by simpa [hp_eq] using hS_grp
            have hvc' : |sE - eE| ≤ radVC := by rw [abs_sub_comm]; exact hvc_lamD
            have hnum_err : |sE - q * p| ≤ radVC + radGrp + (d : ℝ) / (n : ℝ) := by
              linarith [hkkt.trans htie_le_dn]
            have herr_div :
                |(𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g lamStarD p.1} - q| ≤
                  (radVC + radGrp + (d : ℝ) / (n : ℝ)) / p := by
              rw [hcond_eq, show sE / p - q = (sE - q * p) / p by field_simp [hp_pos.ne'],
                abs_div, abs_of_pos hp_pos]
              exact div_le_div_of_nonneg_right hnum_err hp_pos.le
            have hdom := alphaPrime_domination_ineq hρ1 hq0 hq1 hδ0 hδ1 hb_pos hd_pos hn_pos
              hp_le1 hp_gt_α
            have hrad_sum : radVC + radGrp + (d : ℝ) / (n : ℝ) ≤
                2 * √(2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / (n : ℝ)) +
                  √(Real.log (2 * (d : ℝ) / δ) / (2 * (n : ℝ))) +
                  √(Real.log (4 * (d : ℝ) / δ) / (2 * (n : ℝ))) + (d : ℝ) / (n : ℝ) := by
              dsimp [radVC, t_vc, radGrp]; linarith
            exact herr_div.trans ((div_le_div_of_nonneg_right hrad_sum hp_pos.le).trans hdom)

/-- Prediction-set out-of-sample generalization event for `BatchGCP` (Theorem D.8) on a labeled
feature-label distribution $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}}$ with nonconformity
score $s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$. -/
theorem batchGCP_generalization_event {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype ι] (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {ρ : ℝ} (hL : IsLipschitzScoreKernel (scoreKernel κ𝒴 s) ρ)
    {n : ℕ} [NeZero n] {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) :
    ∃ Good : Set (Fin n → 𝒳 × 𝒴),
      MeasurableSet Good ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real Good ∧
      ∀ D ∈ Good, ∀ lamStar lamStarD : EuclideanSpace ℝ ι,
        IsBatchGCPSolution (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f g lamStar →
        IsBatchGCPSolution (empiricalScoreMeasure (scoreSample s D)) q f g lamStarD →
        ∀ i : ι, μ𝒳 (g i) ≠ 0 →
          |((μ𝒳 ⊗ₘ κ𝒴)[|g i ×ˢ Set.univ]).real
              {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (gcpModel f g lamStarD) z.1} - q| ≤
            √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD‖))
              (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i)) := by
  let _ : IsMarkovKernel (scoreKernel κ𝒴 s) := isMarkovKernel_scoreKernel κ𝒴 hs
  obtain ⟨GoodS, hGoodS_meas, hGoodS_prob, hGoodS_cov⟩ :=
    batchGCP_generalization_score_event (n := n) μ𝒳 (scoreKernel κ𝒴 s) hcont hL hq0 hq1 hδ0 hf
      hf_int hg
  have hscore_eq : scoreSample (n := n) s = fun D k ↦ ((D k).1, s (D k)) := by
    ext D k <;> simp
  have hscore_meas : Measurable (scoreSample (n := n) s) := by
    rw [hscore_eq]
    exact measurable_pi_iff.mpr fun k ↦
      (measurable_fst.comp (measurable_pi_apply k)).prodMk (hs.comp (measurable_pi_apply k))
  let φ : 𝒳 × 𝒴 → 𝒳 × ℝ := fun z ↦ (z.1, s z)
  have hφ_meas : Measurable φ := measurable_fst.prodMk hs
  have hmap_single : (μ𝒳 ⊗ₘ κ𝒴).map φ = μ𝒳 ⊗ₘ scoreKernel κ𝒴 s :=
    (compProd_scoreKernel_eq_map μ𝒳 κ𝒴 hs).symm
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).map (scoreSample s) =
      Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ scoreKernel κ𝒴 s := by
    rw [hscore_eq]
    simpa only [hmap_single] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴)
      (f := fun _ : Fin n ↦ φ) (fun _ ↦ hφ_meas.aemeasurable)
  refine ⟨scoreSample s ⁻¹' GoodS, hGoodS_meas.preimage hscore_meas, ?_, ?_⟩
  · have hpre_prob :
        (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real (scoreSample s ⁻¹' GoodS) =
          (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ scoreKernel κ𝒴 s).real GoodS := by
      rw [Measure.real, Measure.real, ← hmap_pi, Measure.map_apply hscore_meas hGoodS_meas]
    rwa [hpre_prob]
  · intro D hD lamStar lamStarD hsol_pop hsol_emp i hgi0
    rw [cond_predictionSet_eq_cond_score μ𝒳 κ𝒴 hs (measurable_gcpModel hf hg lamStarD) (hg i)]
    exact hGoodS_cov (scoreSample s D) hD lamStar lamStarD hsol_pop hsol_emp i hgi0

/-- Borel measurability of the `BatchGCP` out-of-sample generalization event for any measurable
empirical solver `lamStarD`. -/
theorem measurableSet_batchGCP_generalization {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    (n : ℕ) (q δ : ℝ)
    {f : 𝒳 → ℝ} (hf : Measurable f) {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    (lamStar : EuclideanSpace ℝ ι)
    {lamStarD : (Fin n → 𝒳 × ℝ) → EuclideanSpace ℝ ι} (hlamD_meas : Measurable lamStarD) :
    MeasurableSet
      {S : Fin n → 𝒳 × ℝ | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
        |((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
            {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
          √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
            (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} := by
  let 𝒮 : Measure (𝒳 × ℝ) := μ𝒳 ⊗ₘ κ𝒮
  have hset_eq :
      {S : Fin n → 𝒳 × ℝ | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
        |(𝒮[|g i ×ˢ Set.univ]).real
            {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
          √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
            (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} =
      ⋂ i : ι, ⋂ (_ : μ𝒳 (g i) ≠ 0),
        {S : Fin n → 𝒳 × ℝ |
          |(𝒮[|g i ×ˢ Set.univ]).real
              {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
            √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
              (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} := by
    ext S; simp
  rw [hset_eq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hgi0 ↦ ?_
  have hp_pos : 0 < μ𝒳.real (g i) := ENNReal.toReal_pos hgi0 (measure_ne_top μ𝒳 _)
  have hp_eq : 𝒮.real (g i ×ˢ Set.univ) = μ𝒳.real (g i) := compProd_real_prod_univ μ𝒳 κ𝒮 (hg i)
  have hlhs_eq :
      (fun S : Fin n → 𝒳 × ℝ ↦
        |(𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q|) =
      fun S ↦ |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1 ∧ p.1 ∈ g i} /
          μ𝒳.real (g i) - q| := by
    ext S; congr 2
    have hinter : (g i ×ˢ (Set.univ : Set ℝ)) ∩
        {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} =
        {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1 ∧ p.1 ∈ g i} := by
      ext ⟨x, s⟩; simp [and_comm]
    have hmul := ProbabilityTheory.cond_mul_eq_inter ((hg i).prod MeasurableSet.univ)
      {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} 𝒮
    have hmul_r :
        (𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} *
            μ𝒳.real (g i) =
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1 ∧ p.1 ∈ g i} := by
      rw [← hp_eq, ← hinter]; simp only [Measure.real]; rw [← ENNReal.toReal_mul, hmul]
    exact eq_div_of_mul_eq hp_pos.ne' hmul_r
  have hm_lhs : Measurable fun S : Fin n → 𝒳 × ℝ ↦
      |(𝒮[|g i ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| := by
    rw [hlhs_eq]
    have hcdf := (continuous_gcpScoreCDF μ𝒳 hcont hL hf hg (hg i)).measurable.comp hlamD_meas
    exact continuous_abs.measurable.comp ((hcdf.div_const (μ𝒳.real (g i))).sub measurable_const)
  have hm_rhs : Measurable fun S : Fin n → 𝒳 × ℝ ↦
      √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
        (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i)) :=
    (measurable_of_countable (fun b : ℕ ↦
      √(gcpGenAlphaPrime ρ b (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i)))).comp
      (Nat.measurable_ceil.comp
        (measurable_const.max (continuous_norm.measurable.comp hlamD_meas)))
  exact measurableSet_le hm_lhs hm_rhs

/-- **Theorem D.8 (`BatchGCP` out-of-sample generalization)**: for any measurable empirical
`BatchGCP` minimizer $\lambda^*_D : (\mathcal{X} \times \mathbb{R})^n \to \mathbb{R}^\iota$
and population minimizer $\lambda^*$, the out-of-sample group-conditional score coverage event
is measurable and holds with probability at least $1 - \delta$ over i.i.d. samples
$S \sim (\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})^{\otimes n}$. -/
theorem batchGCP_generalization {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {n : ℕ} [NeZero n] {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ κ𝒮))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {lamStar : EuclideanSpace ℝ ι} (hsol_pop : IsBatchGCPSolution (μ𝒳 ⊗ₘ κ𝒮) q f g lamStar)
    {lamStarD : (Fin n → 𝒳 × ℝ) → EuclideanSpace ℝ ι} (hlamD_meas : Measurable lamStarD)
    (hsol_emp : ∀ S : Fin n → 𝒳 × ℝ,
      IsBatchGCPSolution (empiricalScoreMeasure S) q f g (lamStarD S)) :
    MeasurableSet
        {S : Fin n → 𝒳 × ℝ | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
          |((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
              {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
            √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
              (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒮).real
        {S : Fin n → 𝒳 × ℝ | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
          |((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
              {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
            √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
              (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} := by
  refine ⟨measurableSet_batchGCP_generalization μ𝒳 κ𝒮 hcont hL n q δ hf hg lamStar hlamD_meas, ?_⟩
  obtain ⟨Good, _, hGood_prob, hGood_cov⟩ :=
    batchGCP_generalization_score_event (n := n) μ𝒳 κ𝒮 hcont hL hq0 hq1 hδ0 hf hf_int hg
  have hsub : Good ⊆ {S : Fin n → 𝒳 × ℝ | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
      |((μ𝒳 ⊗ₘ κ𝒮)[|g i ×ˢ Set.univ]).real
          {p : 𝒳 × ℝ | p.2 ≤ gcpModel f g (lamStarD S) p.1} - q| ≤
        √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD S‖))
          (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} :=
    fun S hS i hgi0 ↦ hGood_cov S hS lamStar (lamStarD S) hsol_pop (hsol_emp S) i hgi0
  exact hGood_prob.trans (measureReal_mono hsub)

/-- Prediction-set formulation of Theorem D.8 on labeled samples
$D \sim (\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}})^{\otimes n}$ for any empirical
`BatchGCP` minimizer $\lambda^*_D : (\mathcal{X} \times \mathcal{Y})^n \to \mathbb{R}^\iota$. -/
theorem batchGCP_generalization_predictionSet {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype ι] (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    (hcont : IsContinuousUnitScoreKernel (scoreKernel κ𝒴 s))
    {ρ : ℝ} (hL : IsLipschitzScoreKernel (scoreKernel κ𝒴 s) ρ)
    {n : ℕ} [NeZero n] {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 < δ)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s))
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i))
    {lamStar : EuclideanSpace ℝ ι}
    (hsol_pop : IsBatchGCPSolution (μ𝒳 ⊗ₘ scoreKernel κ𝒴 s) q f g lamStar)
    {lamStarD : (Fin n → 𝒳 × 𝒴) → EuclideanSpace ℝ ι}
    (hsol_emp : ∀ D : Fin n → 𝒳 × 𝒴,
      IsBatchGCPSolution (empiricalScoreMeasure (scoreSample s D)) q f g (lamStarD D)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ𝒳 ⊗ₘ κ𝒴).real
      {D : Fin n → 𝒳 × 𝒴 | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
        |((μ𝒳 ⊗ₘ κ𝒴)[|g i ×ˢ Set.univ]).real
            {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (gcpModel f g (lamStarD D)) z.1} - q| ≤
          √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD D‖))
            (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} := by
  obtain ⟨Good, _, hGood_prob, hGood_cov⟩ :=
    batchGCP_generalization_event (n := n) μ𝒳 κ𝒴 hs hcont hL hq0 hq1 hδ0 hf hf_int hg
  have hsub : Good ⊆ {D : Fin n → 𝒳 × 𝒴 | ∀ i : ι, μ𝒳 (g i) ≠ 0 →
      |((μ𝒳 ⊗ₘ κ𝒴)[|g i ×ˢ Set.univ]).real
          {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s (gcpModel f g (lamStarD D)) z.1} - q| ≤
        √(gcpGenAlphaPrime ρ (Nat.ceil (max ‖lamStar‖ ‖lamStarD D‖))
          (max q (1 - q)) (Fintype.card ι) n δ / μ𝒳.real (g i))} :=
    fun D hD i hgi0 ↦ hGood_cov D hD lamStar (lamStarD D) hsol_pop (hsol_emp D) i hgi0
  exact hGood_prob.trans (measureReal_mono hsub)

end BatchGCPGeneralization

end Papers.arxiv_2209_15145

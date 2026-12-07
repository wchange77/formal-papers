module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Klooster, Bent Nielsen, "On
   (in)consistency of M-estimators under contamination", arXiv:2502.09145,
   https://arxiv.org/abs/2502.09145. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09145.Assumptions
public import Papers.arxiv_2502_09145.Boundedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Consistency and Well-Separation of Redescending M-Estimators

Consistency of redescending (`ψStar = 0`) location M-estimators under a fixed asymptotic
proportion of contaminated observations, together with automatic derivation of asymptotic
well-separation (`IsWellSeparatedSampleLoss`) from `IsAssumpDistribution` (`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.mEstimator_consistent_of_wellSeparated`: repaired Closeness/Consistency
  Theorem assuming `IsWellSeparatedSampleLoss` alongside
  `IsAssumpConsistency`.
- `Papers.arxiv_2502_09145.mEstimator_consistent_of_known_scale`: verbatim Closeness/Consistency
  Theorem without `IsWellSeparatedSampleLoss` when the scale is
  known (`σHat n ω = σ₀ * ς`).
- `Papers.arxiv_2502_09145.IsAssumpDistribution.isWellSeparatedSampleLoss`: automatic derivation
  of
  `IsWellSeparatedSampleLoss` from `IsAssumpBoundedness` and `IsAssumpDistribution`.
- Reusable helpers for `RedescendingNormality`:
  `Papers.arxiv_2502_09145.chebyshev_iid_avg_tendstoInProb`,
  `Papers.arxiv_2502_09145.chebyshev_iid_sqrt_sum_boundedInProb`,
  `Papers.arxiv_2502_09145.boundedInProb_of_tendstoInDistribution_gaussian`,
  `Papers.arxiv_2502_09145.sampleLoss_eq_good_add_outlier_const`,
  `Papers.arxiv_2502_09145.exists_abs_deriv_bounds_redescending`,
  `Papers.arxiv_2502_09145.sum_deriv_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2502_09145.exists_mvt_between`.

## Source correspondence

- `\label{theorem-consistency}` in Section 3.3 and Appendix A of
  `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

- `\label{assumption-consistency}`(iii) (line 242) omits asymptotic well-separation of the oracle
  sample loss away from `μ₀` (`IsWellSeparatedSampleLoss`), needed when `σHat ≠ σ₀ * ς` to transfer
  minimizer localization across uniform objective perturbations.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Shared probability, affine-reduction, and calculus helpers -/

section SharedHelpers

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

private lemma compl_lt_of_one_sub_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) {γ : ℝ}
    (hprob : 1 - γ < μ.real S) : μ.real Sᶜ < γ := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
  rw [measureReal_def] at hprob ⊢; linarith

private lemma one_sub_lt_of_compl_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) {γ : ℝ}
    (hcompl : μ.real Sᶜ < γ) : 1 - γ < μ.real S := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
  rw [measureReal_def] at hcompl ⊢; linarith

private lemma tendsto_measureReal_zero {E : (n : ℕ) → Set (Ω n)}
    (h : Tendsto (fun n ↦ P n (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 0) := by
  simpa [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private lemma tendstoInProb_div_const' {X : (n : ℕ) → Ω n → ℝ} {a c : ℝ}
    (hX : TendstoInProb P X (a * c)) (hc : c ≠ 0) :
    TendstoInProb P (fun n ω ↦ X n ω / c) a := by
  simpa only [inv_mul_eq_div, mul_left_comm c⁻¹ a c, inv_mul_cancel₀ hc, mul_one] using
    hX.const_mul c⁻¹

private lemma tendstoInProb_const_seq {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInProb P (fun n _ ↦ c n) 0 := fun η hη ↦
  tendsto_const_nhds.congr' ((hc.eventually (Metric.ball_mem_nhds 0 hη)).mono fun n hn ↦ by
    dsimp only
    have hemp : {ω : Ω n | η ≤ |c n - 0|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hω ↦ by
        rw [Set.mem_ofPred_eq] at hω
        exact not_lt_of_ge hω (by simpa [Real.dist_eq] using hn)
    rw [hemp, measure_empty])

/-- A sequence of measurable real random variables converging in distribution to a non-degenerate
centered Gaussian law `gaussianReal 0 v` (`v ≠ 0`) is bounded in probability. -/
theorem boundedInProb_of_tendstoInDistribution_gaussian [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hX_meas : ∀ n, Measurable (X n))
    (hX_clt : TendstoInDistribution X atTop (id : ℝ → ℝ) P (gaussianReal 0 v)) :
    BoundedInProb P X := by
  rw [boundedInProb_iff_lt_measureReal]; intro γ hγ
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv
    (fun n ↦ (hX_meas n).aemeasurable) HasLaw.id).mp hX_clt
  obtain ⟨M₁, hM₁⟩ := ((tendsto_cdf_atTop (gaussianReal 0 v)).eventually
    (lt_mem_nhds (by linarith : 1 - γ / 4 < 1))).exists
  obtain ⟨M₂, hM₂⟩ := ((tendsto_cdf_atBot (gaussianReal 0 v)).eventually
    (gt_mem_nhds (by positivity : 0 < γ / 4))).exists
  let M : ℝ := max (max M₁ (-M₂)) 1
  have hcdf_hi : 1 - γ / 4 < cdf (gaussianReal 0 v) M :=
    hM₁.trans_le (monotone_cdf _ ((le_max_left _ _).trans (le_max_left _ _)))
  have hcdf_lo : cdf (gaussianReal 0 v) (-M) < γ / 4 :=
    (monotone_cdf _ (by
      linarith [le_max_right M₁ (-M₂), le_max_left (max M₁ (-M₂)) 1])).trans_lt hM₂
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (hpolya.eventually (gt_mem_nhds (by positivity : 0 < γ / 8))).mono fun n hn ↦ ?_⟩
  have hbdd_sup : BddAbove (Set.range fun x : ℝ ↦
      |(P n).real {ω | X n ω ≤ x} - cdf (gaussianReal 0 v) x|) :=
    ⟨2, by
      rintro _ ⟨x, rfl⟩
      have h1 : (P n).real {ω | X n ω ≤ x} ≤ 1 := measureReal_le_one
      have h2 : cdf (gaussianReal 0 v) x ≤ 1 := cdf_le_one _ x
      have h3 : 0 ≤ (P n).real {ω | X n ω ≤ x} := measureReal_nonneg
      have h4 : 0 ≤ cdf (gaussianReal 0 v) x := cdf_nonneg _ x
      exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h_le (x : ℝ) : |(P n).real {ω | X n ω ≤ x} - cdf (gaussianReal 0 v) x| < γ / 8 :=
    (le_csSup hbdd_sup ⟨x, rfl⟩).trans_lt hn
  have h_gt : (P n).real {ω | M < X n ω} < γ / 2 := by
    rw [show {ω | M < X n ω} = {ω | X n ω ≤ M}ᶜ by ext ω; simp]
    exact compl_lt_of_one_sub_lt (measurableSet_le (hX_meas n) measurable_const)
      (by linarith [(abs_lt.mp (h_le M)).1])
  have h_lt : (P n).real {ω | X n ω < -M} < γ / 2 := by
    have hsub_lt : {ω | X n ω < -M} ⊆ {ω | X n ω ≤ -M} := fun _ hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω
    exact (measureReal_mono hsub_lt).trans_lt (by linarith [(abs_lt.mp (h_le (-M))).2])
  have hsub : {ω | M < |X n ω|} ⊆ {ω | M < X n ω} ∪ {ω | X n ω < -M} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, lt_abs] at hω
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith)
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

private lemma good_sum_affine_eq {n : ℕ} (ζ : Finset (Fin n)) (ρ : ℝ → ℝ) (e : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ς m : ℝ) :
    ∑ i ∈ ζ, ρ ((μ₀ + σ₀ * e i - m) / (σ₀ * ς)) = ∑ i ∈ ζ, ρ ((e i - (m - μ₀) / σ₀) / ς) :=
  Finset.sum_congr rfl fun i _ ↦ congrArg ρ (by field_simp [hσ₀]; ring)

private lemma isAssumpBoundedness_normalized {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {σHat : (n : ℕ) → Ω n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {σ₀ ς : ℝ} {rhoTilde : ℝ → ℝ} (hσ₀ : σ₀ ≠ 0)
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde) :
    IsAssumpBoundedness P ε (fun n ω ↦ σHat n ω / σ₀) ζ ρ 1 ς rhoTilde := by
  obtain ⟨hς, hσ_tend, hC, hrest⟩ := isAssumpBoundedness_iff.mp hbdd
  have hσ' : TendstoInProb P (fun n ω ↦ σHat n ω / σ₀) (ς * 1) := by
    simpa only [mul_one] using tendstoInProb_div_const' hσ_tend hσ₀
  exact isAssumpBoundedness_iff.mpr ⟨hς, hσ', hC, hrest⟩

private lemma isAssumpConsistency_normalized {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {μ₀ σ₀ ς : ℝ} (hσ₀ : 0 < σ₀)
    (hcons : IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς) :
    IsAssumpConsistency P ε ζ ρ 0 1 ς := by
  obtain ⟨hout, hlip, hmin⟩ := isAssumpConsistency_iff.mp hcons
  refine isAssumpConsistency_iff.mpr ⟨hout, hlip, fun δ hδ ↦
    (hmin (σ₀ * δ) (mul_pos hσ₀ hδ)).congr fun n ↦ congrArg (P n) ?_⟩
  ext ω; simp only [Set.mem_ofPred_eq, sub_zero, zero_add, one_mul]
  constructor
  · rintro ⟨μ, hμ_min, hμ_ge⟩
    refine ⟨(μ - μ₀) / σ₀, fun ν _ ↦ ?_, by
      rwa [abs_div, abs_of_pos hσ₀, le_div_iff₀ hσ₀, mul_comm]⟩
    change ∑ i ∈ ζ n, ρ ((ε n ω i - (μ - μ₀) / σ₀) / ς) ≤ ∑ i ∈ ζ n, ρ ((ε n ω i - ν) / ς)
    have h1 : ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς)) ≤
        ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * ν)) / (σ₀ * ς)) :=
      hμ_min (Set.mem_univ (μ₀ + σ₀ * ν))
    rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
      add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
  · rintro ⟨ν, hν_min, hν_ge⟩
    refine ⟨μ₀ + σ₀ * ν, fun m _ ↦ ?_, by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ₀]
      exact mul_le_mul_of_nonneg_left hν_ge hσ₀.le⟩
    change ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * ν)) / (σ₀ * ς)) ≤
      ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))
    rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
      add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']
    exact hν_min (Set.mem_univ ((m - μ₀) / σ₀))

private lemma isWellSeparatedSampleLoss_normalized_iff {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {μ₀ σ₀ ς : ℝ} (hσ₀ : 0 < σ₀) :
    IsWellSeparatedSampleLoss P ε ζ ρ μ₀ σ₀ ς ↔ IsWellSeparatedSampleLoss P ε ζ ρ 0 1 ς := by
  have hcongr (δ B η : ℝ) (n : ℕ) :
      {ω | ¬ ∃ ν : ℝ, |ν - μ₀| < σ₀ * δ ∧ ∀ μ : ℝ, σ₀ * δ ≤ |μ - μ₀| → |μ - μ₀| ≤ σ₀ * B →
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - ν) / (σ₀ * ς)) + η ≤
          ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς))} =
      {ω | ¬ ∃ ν : ℝ, |ν - 0| < δ ∧ ∀ μ : ℝ, δ ≤ |μ - 0| → |μ - 0| ≤ B →
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - ν) / (1 * ς)) + η ≤
          ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μ) / (1 * ς))} := by
    ext ω; simp only [Set.mem_ofPred_eq, sub_zero, zero_add, one_mul, not_iff_not]
    constructor
    · rintro ⟨ν, hν_lt, hν_sep⟩
      refine ⟨(ν - μ₀) / σ₀, by rwa [abs_div, abs_of_pos hσ₀, div_lt_iff₀ hσ₀, mul_comm],
        fun μ hμ_ge hμ_le ↦ ?_⟩
      have h := hν_sep (μ₀ + σ₀ * μ)
        (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ₀]
            exact mul_le_mul_of_nonneg_left hμ_ge hσ₀.le)
        (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ₀]
            exact mul_le_mul_of_nonneg_left hμ_le hσ₀.le)
      rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h; exact h
    · rintro ⟨ν, hν_lt, hν_sep⟩
      refine ⟨μ₀ + σ₀ * ν, ?_, fun μ hμ_ge hμ_le ↦ ?_⟩
      · rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ₀]
        exact mul_lt_mul_of_pos_left hν_lt hσ₀
      · have h := hν_sep ((μ - μ₀) / σ₀)
          (by rwa [abs_div, abs_of_pos hσ₀, le_div_iff₀ hσ₀, mul_comm])
          (by rwa [abs_div, abs_of_pos hσ₀, div_le_iff₀ hσ₀, mul_comm])
        rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
          add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']; exact h
  rw [isWellSeparatedSampleLoss_iff, isWellSeparatedSampleLoss_iff]
  constructor
  · intro h δ hδ B hB
    obtain ⟨η, hη, ht⟩ := h (σ₀ * δ) (mul_pos hσ₀ hδ) (σ₀ * B) (mul_pos hσ₀ hB)
    exact ⟨η, hη, ht.congr fun n ↦ congrArg (P n) (hcongr δ B η n)⟩
  · intro h δ hδ B hB
    obtain ⟨η, hη, ht⟩ := h (δ / σ₀) (div_pos hδ hσ₀) (B / σ₀) (div_pos hB hσ₀)
    refine ⟨η, hη, ht.congr fun n ↦ congrArg (P n) ?_⟩
    simpa [mul_div_cancel₀ _ hσ₀.ne'] using (hcongr (δ / σ₀) (B / σ₀) η n).symm

private lemma isAssumpDistribution_normalized [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {μ₀ σ₀ ς Vς : ℝ} (hσ₀ : 0 < σ₀)
    (hdist : IsAssumpDistribution P ε σHat ζ ρ μ₀ σ₀ ς Vς) :
    IsAssumpDistribution P ε (fun n ω ↦ σHat n ω / σ₀) ζ ρ 0 1 ς Vς := by
  obtain ⟨hVς, hσ_rate, hQ, hdiff2, ⟨μHatZeta, hμZ_meas, hμZ_min, hμZ_clt, hμZ_uniq⟩⟩ :=
    isAssumpDistribution_iff.mp hdist
  let νHatZeta : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (μHatZeta n ω - μ₀) / σ₀
  have hνZ_min : ∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς)))
      Set.univ (νHatZeta n ω) := fun n ω m _ ↦ by
    change ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - νHatZeta n ω) / (1 * ς)) ≤
      ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς))
    simp only [zero_add, one_mul]
    have h1 : ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μHatZeta n ω) / (σ₀ * ς)) ≤
        ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * m)) / (σ₀ * ς)) :=
      hμZ_min n ω (Set.mem_univ (μ₀ + σ₀ * m))
    rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
      add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
  have hνZ_clt : TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (νHatZeta n ω - 0)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς))) := by
    have hdiv := hμZ_clt.continuous_comp (g := fun x ↦ x / σ₀) (continuous_id.div_const σ₀)
    have hlaw : HasLaw (fun x : ℝ ↦ x / σ₀) (gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς)))
        (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))) := by
      have h := gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0
        (Real.toNNReal (σ₀ ^ 2 * Vς)))) σ₀
      have hv : Real.toNNReal (σ₀ ^ 2 * Vς) / NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀) =
          Real.toNNReal (1 ^ 2 * Vς) := by
        ext; simp only [NNReal.coe_div, NNReal.coe_mk,
          Real.coe_toNNReal _ (by positivity : 0 ≤ σ₀ ^ 2 * Vς), one_pow, one_mul,
          Real.coe_toNNReal _ hVς.le]
        field_simp [hσ₀.ne']
      rwa [zero_div, hv] at h
    have hfun : (fun n ω ↦ √((ζ n).card : ℝ) * (νHatZeta n ω - 0)) =
        fun n ω ↦ (√((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) / σ₀ := by
      ext n ω; dsimp only [νHatZeta]; ring
    rw [hfun]; refine ⟨hdiv.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))).map (fun x ↦ x / σ₀),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς))).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        simp only [ProbabilityMeasure.coe_mk, Measure.map_id]; exact hlaw.map_eq)
    exact hlim_eq ▸ hdiv.tendsto
  have hνZ_uniq : ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ,
      IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς))) Set.univ μ ∧
        δ ≤ √(n : ℝ) * |μ - νHatZeta n ω|}) atTop (𝓝 0) := fun δ hδ ↦
    (hμZ_uniq (σ₀ * δ) (mul_pos hσ₀ hδ)).congr fun n ↦ congrArg (P n) <| by
      ext ω; simp only [Set.mem_ofPred_eq, zero_add, one_mul]
      constructor
      · rintro ⟨μ, hμ_min, hμ_ge⟩
        refine ⟨(μ - μ₀) / σ₀, fun m _ ↦ ?_, ?_⟩
        · change ∑ i ∈ ζ n, ρ ((ε n ω i - (μ - μ₀) / σ₀) / ς) ≤ ∑ i ∈ ζ n, ρ ((ε n ω i - m) / ς)
          have h1 : ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς)) ≤
              ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * m)) / (σ₀ * ς)) :=
            hμ_min (Set.mem_univ (μ₀ + σ₀ * m))
          rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
            add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
        · dsimp only [νHatZeta]
          rw [← sub_div, show μ - μ₀ - (μHatZeta n ω - μ₀) = μ - μHatZeta n ω by ring,
            abs_div, abs_of_pos hσ₀, ← mul_div_assoc, le_div_iff₀ hσ₀, mul_comm]; exact hμ_ge
      · rintro ⟨ν, hν_min, hν_ge⟩
        refine ⟨μ₀ + σ₀ * ν, fun m _ ↦ ?_, ?_⟩
        · change ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * ν)) / (σ₀ * ς)) ≤
            ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))
          rw [good_sum_affine_eq _ _ _ _ hσ₀.ne', good_sum_affine_eq _ _ _ _ hσ₀.ne',
            add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']
          exact hν_min (Set.mem_univ ((m - μ₀) / σ₀))
        · dsimp only [νHatZeta] at hν_ge
          have hdiff : μ₀ + σ₀ * ν - μHatZeta n ω = σ₀ * (ν - (μHatZeta n ω - μ₀) / σ₀) := by
            field_simp [hσ₀.ne']; ring
          rw [hdiff, abs_mul, abs_of_pos hσ₀, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hν_ge hσ₀.le
  exact isAssumpDistribution_iff.mpr ⟨hVς, by simpa only [div_one] using hσ_rate, hQ, hdiff2,
    ⟨νHatZeta, fun n ↦ ((hμZ_meas n).sub_const μ₀).div_const σ₀, hνZ_min, hνZ_clt, hνZ_uniq⟩⟩

private lemma exists_measurable_min_affine {ρ : ℝ → ℝ} {xStar ρStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {σHat : (n : ℕ) → Ω n → ℝ} (μ₀ σ₀ : ℝ)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Ω n → ℝ, Measurable T ∧
      ∀ ω, IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (T ω) :=
  exists_measurable_isMinOn_sampleLoss hρ hn (Measurable.of_eval fun i ↦
    measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp (hε_meas n))))
    (hσ_meas n)

private lemma tendstoInProb_of_part1_and_measurable_min [∀ n, IsProbabilityMeasure (P n)]
    {f : (n : ℕ) → Ω n → ℝ → ℝ} {μ₀ : ℝ}
    (hpart1 : ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧ ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (f n ω) Set.univ μ →
        |μ - μ₀| < δ)
    (hmin : ∀ n, 1 ≤ n → ∃ T : Ω n → ℝ, Measurable T ∧ ∀ ω, IsMinOn (f n ω) Set.univ (T ω)) :
    ∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω, IsMinOn (f n ω) Set.univ (μHat n ω)) ∧
      TendstoInProb P μHat μ₀ := by
  classical
  let μHat : (n : ℕ) → Ω n → ℝ := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hmin n hn) else fun _ ↦ 0
  have hmeas : ∀ n, 1 ≤ n → Measurable (μHat n) := fun n hn ↦ by
    dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).1
  have hisMin : ∀ n, 1 ≤ n → ∀ ω, IsMinOn (f n ω) Set.univ (μHat n ω) := fun n hn ω ↦ by
    dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).2 ω
  refine ⟨μHat, hmeas, hisMin, tendstoInProb_iff_measureReal.mpr fun δ hδ ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro γ hγ
  obtain ⟨n₀, hn₀⟩ := hpart1 δ hδ γ hγ
  refine eventually_atTop.mpr ⟨max 1 n₀, fun n hn ↦ ?_⟩
  obtain ⟨S, hS_meas, hS_prob, hS_close⟩ := hn₀ n ((le_max_right 1 n₀).trans hn)
  have hsub : {ω | δ ≤ |μHat n ω - μ₀|} ⊆ Sᶜ := fun ω hω hmem ↦
    not_lt_of_ge hω (hS_close ω hmem _ (hisMin n ((le_max_left 1 n₀).trans hn) ω))
  have hlt := (measureReal_mono hsub).trans_lt (compl_lt_of_one_sub_lt hS_meas hS_prob)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

/-- For a redescending loss (`ψStar = 0`), when all outlier observations satisfy
`(B + σHat * xStar)^2 < (e j)^2`, the sample loss at any `|μ| ≤ B` decomposes as the good-sample
loss plus the constant `(ζᶜ.card : ℝ) * ρStar`. -/
theorem sampleLoss_eq_good_add_outlier_const {ρ : ℝ → ℝ} {xStar ρStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) {n : ℕ} {ζ : Finset (Fin n)} (e : Fin n → ℝ)
    {σHat B μ : ℝ} (hσ : 0 < σHat) (hμ : |μ| ≤ B)
    (hout : ∀ j ∉ ζ, (B + σHat * xStar) ^ 2 < (e j) ^ 2) :
    sampleLoss ρ e σHat μ = (∑ i ∈ ζ, ρ ((e i - μ) / σHat)) + ((ζᶜ.card : ℝ) * ρStar) := by
  rw [sampleLoss_apply, ← Finset.sum_add_sum_compl ζ]; congr 1
  have hconst : ∀ j ∈ ζᶜ, ρ ((e j - μ) / σHat) = ρStar := fun j hj ↦ by
    have hsq := hout j (Finset.mem_compl.mp hj)
    have hnonneg : 0 ≤ B + σHat * xStar :=
      add_nonneg ((abs_nonneg μ).trans hμ) (mul_nonneg hσ.le hρ.xStar_pos.le)
    have hlt_abs : B + σHat * xStar < |e j| := by
      have h1 : (B + σHat * xStar) ^ 2 < |e j| ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (e j)]
    have hge : xStar ≤ |(e j - μ) / σHat| := by
      rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      linarith [abs_sub_abs_le_abs_sub (e j) μ]
    simpa only [zero_mul, add_zero] using hρ.tail_eq hge
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

private lemma good_sampleAvg_diff_le_lipschitz {ρ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ C * |x₁ - x₂|)
    {n : ℕ} (ζ : Finset (Fin n)) (e : Fin n → ℝ) {σHat ς B μ : ℝ} (hμ : |μ| ≤ B) :
    |((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ ((e i - μ) / σHat)) -
        ((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, ρ ((e i - μ) / ς))| ≤
      C * |σHat⁻¹ - ς⁻¹| * (((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (e i) ^ 2) + 1 + B) := by
  by_cases hζ : ζ.card = 0
  · have hemp : ζ = ∅ := Finset.card_eq_zero.mp hζ
    subst hemp
    simp only [Finset.card_empty, Nat.cast_zero, inv_zero, zero_mul, sub_self, abs_zero]
    have hB : 0 ≤ B := (abs_nonneg μ).trans hμ; positivity
  have hh_pos : (0 : ℝ) < (ζ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hζ)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hsum_le : |∑ i ∈ ζ, (ρ ((e i - μ) / σHat) - ρ ((e i - μ) / ς))| ≤
      ∑ i ∈ ζ, (C * |σHat⁻¹ - ς⁻¹| * ((e i) ^ 2 + 1 + B)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 := hlip ((e i - μ) / σHat) ((e i - μ) / ς)
    rw [show (e i - μ) / σHat - (e i - μ) / ς = (e i - μ) * (σHat⁻¹ - ς⁻¹) by ring, abs_mul] at h1
    have h2 : |e i - μ| ≤ (e i) ^ 2 + 1 + B := by
      have habs : |e i| ≤ (e i) ^ 2 + 1 := by nlinarith [sq_nonneg (|e i| - 1), sq_abs (e i)]
      linarith [abs_sub (e i) μ]
    have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (abs_nonneg (σHat⁻¹ - ς⁻¹)))
    nlinarith
  have hsum_eq : ∑ i ∈ ζ, (C * |σHat⁻¹ - ς⁻¹| * ((e i) ^ 2 + 1 + B)) =
      C * |σHat⁻¹ - ς⁻¹| * ((∑ i ∈ ζ, (e i) ^ 2) + (ζ.card : ℝ) * (1 + B)) := by
    rw [← Finset.mul_sum]; congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_eq) (inv_nonneg.mpr hh_pos.le)
  refine hmul.trans_eq ?_
  have hne : (ζ.card : ℝ) ≠ 0 := hh_pos.ne'; field_simp [hne]; ring

/-- Uniform bounds on `|deriv ρ|` and `|deriv (deriv ρ)|` for a `C²` redescending M-estimator
loss (`ψStar = 0`). -/
theorem exists_abs_deriv_bounds_redescending {ρ : ℝ → ℝ} {xStar ρStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hdiff : ContDiff ℝ 2 ρ) :
    (∃ M₁ > 0, ∀ x : ℝ, |deriv ρ x| ≤ M₁) ∧
    (∃ M₂ > 0, ∀ x : ℝ, |deriv (deriv ρ) x| ≤ M₂) := by
  have hopen : IsOpen {y : ℝ | xStar < |y|} := isOpen_lt continuous_const continuous_abs
  have hderiv_zero {x : ℝ} (hx : xStar < |x|) : deriv ρ x = 0 := by
    have hev : ρ =ᶠ[𝓝 x] fun _ ↦ ρStar := Filter.eventually_of_mem (hopen.mem_nhds hx)
      fun y hy ↦ by simpa using hρ.tail_eq hy.le
    rw [hev.deriv_eq, deriv_const]
  have hderiv2_zero {x : ℝ} (hx : xStar < |x|) : deriv (deriv ρ) x = 0 := by
    have hev : deriv ρ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hderiv_zero hy
    rw [hev.deriv_eq, deriv_const]
  have hbound_of {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_zero : ∀ x, xStar < |x| → g x = 0) :
      ∃ M > 0, ∀ x : ℝ, |g x| ≤ M := by
    have hcomp : IsCompact (Set.Icc (-xStar - 1) (xStar + 1)) := isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
    rcases le_or_gt |x| xStar with hx | hx
    · exact (Real.norm_eq_abs _ ▸ hM₀ x ⟨by linarith [(abs_le.mp hx).1],
        by linarith [(abs_le.mp hx).2]⟩).trans (le_max_left _ _)
    · rw [hg_zero x hx, abs_zero]; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
  have hcont2 : Continuous (deriv (deriv ρ)) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) ρ from hdiff)).2.2).continuous_deriv
      (le_refl 1)
  exact ⟨hbound_of (hdiff.continuous_deriv (by decide)) fun _ ↦ hderiv_zero,
    hbound_of hcont2 fun _ ↦ hderiv2_zero⟩

/-- First-order optimality condition: a local minimizer `μ` of `m ↦ ∑ i ∈ ζ, ρ ((e i - m) / σHat)`
with `σHat ≠ 0` and differentiable `ρ` satisfies `∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) = 0`. -/
theorem sum_deriv_eq_zero_of_isLocalMin {ρ : ℝ → ℝ} (hρ_diff : Differentiable ℝ ρ)
    {n : ℕ} (ζ : Finset (Fin n)) (e : Fin n → ℝ) {σHat μ : ℝ} (hσ : σHat ≠ 0)
    (hmin : IsLocalMin (fun m ↦ ∑ i ∈ ζ, ρ ((e i - m) / σHat)) μ) :
    ∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) = 0 := by
  have hg_deriv : HasDerivAt (fun m ↦ ∑ i ∈ ζ, ρ ((e i - m) / σHat))
      (∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) * (-σHat⁻¹)) μ :=
    HasDerivAt.fun_sum (u := ζ) fun i _ ↦ (hρ_diff ((e i - μ) / σHat)).hasDerivAt.comp μ
      (by simpa [neg_div] using ((hasDerivAt_id μ).const_sub (e i)).div_const σHat)
  have hzero : deriv (fun m ↦ ∑ i ∈ ζ, ρ ((e i - m) / σHat)) μ = 0 := hmin.deriv_eq_zero
  rw [hg_deriv.deriv, ← Finset.sum_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (neg_ne_zero.mpr (inv_ne_zero hσ))

/-- Symmetric Mean Value Theorem for globally differentiable `f : ℝ → ℝ`: there exists `c`
between `a` and `b` (`|c - a| ≤ |b - a|`) such that `f b - f a = deriv f c * (b - a)`. -/
theorem exists_mvt_between {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b : ℝ) :
    ∃ c : ℝ, |c - a| ≤ |b - a| ∧ f b - f a = deriv f c * (b - a) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, by simp, by simp⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn
        (fun x _ ↦ hf.differentiableAt.differentiableWithinAt)
      refine ⟨c, ?_, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm⟩
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hc.2]
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt hf.continuous.continuousOn
        (fun x _ ↦ hf.differentiableAt.differentiableWithinAt)
      refine ⟨c, ?_, by linarith [(eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope]⟩
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hc.1]

/-- Weak law of large numbers via Chebyshev's inequality for triangular arrays of i.i.d.
uncontaminated `L²` observables indexed by `ζ n`. -/
theorem chebyshev_iid_avg_tendstoInProb [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) {Q : Measure ℝ}
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_Lp : MemLp f 2 Q) :
    TendstoInProb P (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, f (ε n ω i)) (∫ x, f x ∂Q) := by
  rw [tendstoInProb_iff]; intro η hη
  let m : ℝ := ∫ x, f x ∂Q; let v : ℝ := variance f Q
  have hbound : ∀ᶠ n in atTop, P n {ω | η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) - m|} ≤
      ENNReal.ofReal (v / (η ^ 2 * ((ζ n).card : ℝ))) :=
    hζ.eventually_nonempty.mono fun n hζ_ne ↦ by
      have hh_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
      let X : ζ n → Ω n → ℝ := fun i ω ↦ f (ε n ω i.1)
      have hX_ind : iIndepFun X (P n) := (hind n).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
      have hX_Lp (i : ζ n) : MemLp (X i) 2 (P n) :=
        (memLp_map_measure_iff (by rw [(hlaw n i).map_eq]; exact hf_meas.aestronglyMeasurable)
          (hlaw n i).aemeasurable).mp (by rwa [(hlaw n i).map_eq])
      have hX_int (i : ζ n) : ∫ ω, X i ω ∂(P n) = m := by
        dsimp only [X]; rw [← integral_map (hlaw n i).aemeasurable hf_meas.aestronglyMeasurable,
          (hlaw n i).map_eq]
      have hX_var (i : ζ n) : variance (X i) (P n) = v := by
        rw [show X i = f ∘ (fun ω ↦ ε n ω i.1) from rfl,
          ← variance_map (by rw [(hlaw n i).map_eq]; exact hf_meas.aemeasurable)
            (hlaw n i).aemeasurable, (hlaw n i).map_eq]
      let S : Ω n → ℝ := fun ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i : ζ n, X i ω
      have hS_Lp : MemLp S 2 (P n) :=
        (memLp_finsetSum Finset.univ fun i _ ↦ hX_Lp i).const_mul ((ζ n).card : ℝ)⁻¹
      have hS_mean : ∫ ω, S ω ∂(P n) = m := by
        dsimp only [S]
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_Lp i).integrable one_le_two]
        simp only [hX_int, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          inv_mul_cancel_left₀ hh_pos.ne']
      have hS_var : variance S (P n) = v / (ζ n).card := by
        dsimp only [S]
        rw [variance_const_mul, show (fun ω ↦ ∑ i : ζ n, X i ω) = ∑ i : ζ n, X i by ext ω; simp,
          IndepFun.variance_sum (fun i _ ↦ hX_Lp i) (fun i _ j _ hij ↦ hX_ind.indepFun hij)]
        simp only [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp [hh_pos.ne']
      have hcheb := meas_ge_le_variance_div_sq hS_Lp hη
      rw [hS_mean, hS_var, div_div, mul_comm ((ζ n).card : ℝ)] at hcheb
      refine (measure_mono fun ω hω ↦ ?_).trans hcheb
      rw [Set.mem_ofPred_eq] at hω ⊢
      rwa [show S ω = ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) from by
        dsimp only [S, X]; rw [Finset.sum_coe_sort (ζ n) (fun i ↦ f (ε n ω i))]]
  have htend_rhs : Tendsto (fun n ↦ ENNReal.ofReal (v / (η ^ 2 * ((ζ n).card : ℝ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (hζ.tendsto_card_real.const_mul_atTop (sq_pos_of_pos hη)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- `O_p(1)` tightness via Chebyshev's inequality for centered `h⁻¹/²`-scaled i.i.d. sums indexed
by `ζ n`. -/
theorem chebyshev_iid_sqrt_sum_boundedInProb [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) {Q : Measure ℝ}
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_Lp : MemLp f 2 Q) (hf_mean : ∫ x, f x ∂Q = 0) :
    BoundedInProb P (fun n ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i)) := by
  rw [boundedInProb_iff]; intro γ hγ
  let v : ℝ := variance f Q; have hv_nn : 0 ≤ v := variance_nonneg f Q
  let M : ℝ := √(v / γ) + 1; have hM : 0 < M := by positivity
  refine ⟨M, hM, hζ.eventually_nonempty.mono fun n hζ_ne ↦ ?_⟩
  have hh_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  let X : ζ n → Ω n → ℝ := fun i ω ↦ f (ε n ω i.1)
  have hX_ind : iIndepFun X (P n) := (hind n).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hX_Lp (i : ζ n) : MemLp (X i) 2 (P n) :=
    (memLp_map_measure_iff (by rw [(hlaw n i).map_eq]; exact hf_meas.aestronglyMeasurable)
      (hlaw n i).aemeasurable).mp (by rwa [(hlaw n i).map_eq])
  have hX_int (i : ζ n) : ∫ ω, X i ω ∂(P n) = 0 := by
    dsimp only [X]; rw [← integral_map (hlaw n i).aemeasurable hf_meas.aestronglyMeasurable,
      (hlaw n i).map_eq, hf_mean]
  have hX_var (i : ζ n) : variance (X i) (P n) = v := by
    rw [show X i = f ∘ (fun ω ↦ ε n ω i.1) from rfl,
      ← variance_map (by rw [(hlaw n i).map_eq]; exact hf_meas.aemeasurable)
        (hlaw n i).aemeasurable, (hlaw n i).map_eq]
  let S : Ω n → ℝ := fun ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i : ζ n, X i ω
  have hS_Lp : MemLp S 2 (P n) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hX_Lp i).const_mul (√((ζ n).card : ℝ))⁻¹
  have hS_mean : ∫ ω, S ω ∂(P n) = 0 := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_Lp i).integrable one_le_two]
    simp [hX_int]
  have hS_var : variance S (P n) = v := by
    dsimp only [S]
    rw [variance_const_mul, show (fun ω ↦ ∑ i : ζ n, X i ω) = ∑ i : ζ n, X i by ext ω; simp,
      IndepFun.variance_sum (fun i _ ↦ hX_Lp i) (fun i _ j _ hij ↦ hX_ind.indepFun hij)]
    simp only [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt hh_pos.le]; field_simp [hh_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hS_Lp hM
  rw [hS_mean, hS_var] at hcheb
  refine (measure_mono fun ω hω ↦ ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rw [show S ω = (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) from by
      dsimp only [S, X]; rw [Finset.sum_coe_sort (ζ n) (fun i ↦ f (ε n ω i))], sub_zero]
    exact hω.le
  · have hM_sq : v / γ ≤ M ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [M]; linarith : √(v / γ) ≤ M) 2
      rwa [Real.sq_sqrt (div_nonneg hv_nn hγ.le)] at h2
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr
      ((div_le_iff₀ hγ).mp hM_sq |>.trans_eq (mul_comm _ _))

end SharedHelpers

/-! ### Theorem 3.2: Closeness and Consistency -/

section ConsistencyTheorem

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

private lemma mEstimator_consistent_of_wellSeparated_normalized
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hζ : IsContaminationIndexSeq ζ lam)
    (hlam : 1 / (2 - rhoTilde ς / ρStar) < lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ 1 ς rhoTilde)
    (hcons : IsAssumpConsistency P ε ζ ρ 0 1 ς)
    (hsep : IsWellSeparatedSampleLoss P ε ζ ρ 0 1 ς) :
    ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ → |μ| < δ := by
  have hς : 0 < ς := hbdd.1
  obtain ⟨hout_tend, ⟨C, hC_pos, hlip⟩, _⟩ := isAssumpConsistency_iff.mp hcons
  have hbdd_part1 := (mEstimator_bounded_normalized hρ hζ hε_meas hσ_meas hbdd
    (Or.inr ⟨rfl, hlam⟩)).1
  intro δ hδ γ hγ
  obtain ⟨B₀, hB₀, n_bdd, hn_bdd⟩ := hbdd_part1 (γ / 5) (by positivity)
  let B : ℝ := max B₀ δ; have hB : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  obtain ⟨η, hη, hsep_tend⟩ := (isWellSeparatedSampleLoss_iff.mp hsep) δ hδ B hB
  obtain ⟨K, hK, hn_mom⟩ := boundedInProb_iff_lt_measureReal.mp hbdd.2.2.1 (γ / 5) (by positivity)
  let M_out : ℝ := (B + 2 * ς * xStar) ^ 2
  have hσ_tend : TendstoInProb P σHat ς := by simpa only [mul_one] using hbdd.2.1
  let α_inv : ℝ := η / (3 * C * (K + 1 + B))
  have hM_ev := (tendsto_measureReal_zero (hout_tend M_out)).eventually
    (gt_mem_nhds (by positivity : 0 < γ / 5))
  have hσ_ev := (tendstoInProb_iff_measureReal.mp hσ_tend (ς / 2) (half_pos hς)).eventually
    (gt_mem_nhds (by positivity : 0 < γ / 10))
  have hinv_ev := (tendstoInProb_iff_measureReal.mp (hσ_tend.inv hς.ne') α_inv
    (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < γ / 10))
  have hsep_ev := (tendsto_measureReal_zero hsep_tend).eventually
    (gt_mem_nhds (by positivity : 0 < γ / 5))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hζ.eventually_nonempty.and (hn_mom.and
    (hM_ev.and (hσ_ev.and (hinv_ev.and hsep_ev)))))
  refine ⟨max n_bdd n₁, fun n hn ↦ ?_⟩
  obtain ⟨S₀, hS₀_meas, hS₀_prob, hS₀_bdd⟩ := hn_bdd n ((le_max_left _ _).trans hn)
  obtain ⟨hζ_ne, hmom_n, hM_n, hσ_n, hinv_n, hsep_n⟩ := hn₁ n ((le_max_right _ _).trans hn)
  let E_mom : Set (Ω n) := {ω | ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2 ≤ K}
  let E_out : Set (Ω n) := {ω | ∀ j ∉ ζ n, M_out < (ε n ω j) ^ 2}
  let E_σ : Set (Ω n) := {ω | |σHat n ω - ς| < ς / 2 ∧ |(σHat n ω)⁻¹ - ς⁻¹| < α_inv}
  let E_sep_bad : Set (Ω n) := {ω | ¬ ∃ ν : ℝ, |ν - 0| < δ ∧ ∀ μ : ℝ, δ ≤ |μ - 0| →
    |μ - 0| ≤ B → ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - ν) / (1 * ς)) + η ≤
      ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μ) / (1 * ς))}
  let E_sep : Set (Ω n) := (toMeasurable (P n) E_sep_bad)ᶜ
  have hE_mom_meas : MeasurableSet E_mom := measurableSet_le (Measurable.const_mul
    (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp (hε_meas n)).pow_const 2) _)
    measurable_const
  have hE_out_meas : MeasurableSet E_out := by
    have heq : E_out = ⋂ (j : Fin n) (_ : j ∉ ζ n), {ω | M_out < (ε n ω j) ^ 2} := by
      ext ω; simp [E_out]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const (((measurable_pi_apply j).comp (hε_meas n)).pow_const 2)
  have hE_σ_meas : MeasurableSet E_σ :=
    (measurableSet_lt (continuous_abs.measurable.comp ((hσ_meas n).sub_const ς))
      measurable_const).inter
    (measurableSet_lt (continuous_abs.measurable.comp ((hσ_meas n).inv.sub_const ς⁻¹))
      measurable_const)
  let S : Set (Ω n) := S₀ ∩ E_mom ∩ E_out ∩ E_σ ∩ E_sep
  have hS_meas : MeasurableSet S := (((hS₀_meas.inter hE_mom_meas).inter hE_out_meas).inter
    hE_σ_meas).inter (measurableSet_toMeasurable (P n) E_sep_bad).compl
  have hS_compl : (P n).real Sᶜ < γ := by
    have hsub : Sᶜ ⊆ S₀ᶜ ∪ E_momᶜ ∪ E_outᶜ ∪ E_σᶜ ∪ E_sepᶜ := fun ω hω ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and] at hω ⊢; tauto
    have hc1 := compl_lt_of_one_sub_lt hS₀_meas hS₀_prob
    have hc2 : (P n).real E_momᶜ < γ / 5 := (measureReal_mono fun ω hω ↦ by
      simp only [E_mom, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact hω.trans_le (le_abs_self _)).trans_lt hmom_n
    have hc3 : (P n).real E_outᶜ < γ / 5 := by
      rwa [show E_outᶜ = {ω | ∃ j ∉ ζ n, (ε n ω j) ^ 2 ≤ M_out} by ext ω; simp [E_out]]
    have hc4 : (P n).real E_σᶜ < γ / 5 := by
      have hsub_σ : E_σᶜ ⊆ {ω | ς / 2 ≤ |σHat n ω - ς|} ∪ {ω | α_inv ≤ |(σHat n ω)⁻¹ - ς⁻¹|} :=
        fun ω hω ↦ by
          simp only [E_σ, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
            not_and_or, not_lt] at hω ⊢; exact hω
      exact (measureReal_mono hsub_σ).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))
    have hc5 : (P n).real E_sepᶜ < γ / 5 := by
      rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hsep_n
    have h1 := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le (μ := P n) (S₀ᶜ ∪ E_momᶜ ∪ E_outᶜ) E_σᶜ
    have h3 := measureReal_union_le (μ := P n) (S₀ᶜ ∪ E_momᶜ) E_outᶜ
    have h4 := measureReal_union_le (μ := P n) S₀ᶜ E_momᶜ
    linarith
  refine ⟨S, hS_meas, one_sub_lt_of_compl_lt hS_meas hS_compl,
    fun ω ⟨⟨⟨⟨hωS₀, hωmom⟩, hωout⟩, hωσ⟩, hωsep⟩ μ hμ_min ↦ ?_⟩
  have hμ_le_B : |μ| ≤ B := (hS₀_bdd ω hωS₀ μ hμ_min).trans (le_max_left _ _)
  by_contra hμ_ge; push Not at hμ_ge
  have hnot_bad : ω ∉ E_sep_bad := fun hbad ↦ hωsep (subset_toMeasurable (P n) E_sep_bad hbad)
  simp only [E_sep_bad, Set.mem_ofPred_eq, not_not, sub_zero, zero_add, one_mul] at hnot_bad
  obtain ⟨ν, hν_lt, hν_sep⟩ := hnot_bad
  have hν_le_B : |ν| ≤ B := hν_lt.le.trans (le_max_right _ _)
  have hσ_pos : 0 < σHat n ω := by linarith [(abs_lt.mp hωσ.1).1]
  have hout_σ (j : Fin n) (hj : j ∉ ζ n) : (B + σHat n ω * xStar) ^ 2 < (ε n ω j) ^ 2 :=
    (pow_le_pow_left₀ (by positivity [hρ.xStar_pos])
      (by nlinarith [(abs_lt.mp hωσ.1).2, hρ.xStar_pos]) 2).trans_lt (hωout j hj)
  have hL_μ := sampleLoss_eq_good_add_outlier_const hρ (ε n ω) hσ_pos hμ_le_B hout_σ
  have hL_ν := sampleLoss_eq_good_add_outlier_const hρ (ε n ω) hσ_pos hν_le_B hout_σ
  have hgood_le : ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / σHat n ω) ≤
      ∑ i ∈ ζ n, ρ ((ε n ω i - ν) / σHat n ω) := by
    have hmin : sampleLoss ρ (ε n ω) (σHat n ω) μ ≤ sampleLoss ρ (ε n ω) (σHat n ω) ν :=
      hμ_min (Set.mem_univ ν)
    rw [hL_μ, hL_ν] at hmin; linarith
  have hh_pos : (0 : ℝ) < ((ζ n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  have havg_le := mul_le_mul_of_nonneg_left hgood_le (inv_nonneg.mpr hh_pos.le)
  have hdiff_bound (m : ℝ) (hm : |m| ≤ B) :
      |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - m) / σHat n ω) -
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - m) / ς)| < η / 3 := by
    have h1 := good_sampleAvg_diff_le_lipschitz hC_pos.le hlip (ζ n) (ε n ω) (σHat := σHat n ω)
      (ς := ς) hm
    have h2 : (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2) + 1 + B ≤ K + 1 + B := by
      linarith [show ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2 ≤ K from hωmom]
    have h3 : C * |(σHat n ω)⁻¹ - ς⁻¹| * (K + 1 + B) < C * α_inv * (K + 1 + B) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hωσ.2 hC_pos) (by positivity)
    have h4 : C * α_inv * (K + 1 + B) = η / 3 := by
      dsimp only [α_inv]; have hpos : (K + 1 + B) ≠ 0 := by positivity
      field_simp [hC_pos.ne', hpos]
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_pos.le (abs_nonneg ((σHat n ω)⁻¹ - ς⁻¹)))
    linarith
  linarith [(abs_lt.mp (hdiff_bound μ hμ_le_B)).1, (abs_lt.mp (hdiff_bound ν hν_le_B)).2,
    hν_sep μ hμ_ge hμ_le_B]

/-- Repaired Closeness and Consistency Theorem: for a redescending
M-estimator loss (`ψStar = 0`) with `lam > 1 / (2 - rhoTilde ς / ρStar)`, under
`IsAssumpBoundedness`, `IsAssumpConsistency`, and `IsWellSeparatedSampleLoss`, all global
minimizers of `sampleLoss` concentrate arbitrarily close to `μ₀` on high-probability measurable
sets, and there exists a measurable global minimizer sequence converging to `μ₀` in probability. -/
theorem mEstimator_consistent_of_wellSeparated
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar : ℝ} (μ₀ : ℝ) {σ₀ ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam : 1 / (2 - rhoTilde ς / ρStar) < lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hcons : IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς)
    (hsep : IsWellSeparatedSampleLoss P ε ζ ρ μ₀ σ₀ ς) :
    (∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          |μ - μ₀| < δ) ∧
    (∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω)) ∧
      TendstoInProb P μHat μ₀) := by
  have hpart1_norm := mEstimator_consistent_of_wellSeparated_normalized hρ hζ hlam hε_meas
    (fun n ↦ (hσ_meas n).div_const σ₀) (isAssumpBoundedness_normalized hσ₀.ne' hbdd)
    (isAssumpConsistency_normalized hσ₀ hcons)
    ((isWellSeparatedSampleLoss_normalized_iff hσ₀).mp hsep)
  have hpart1 : ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧ ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          |μ - μ₀| < δ := by
    intro δ hδ γ hγ
    obtain ⟨n₀, hn₀⟩ := hpart1_norm (δ / σ₀) (div_pos hδ hσ₀) γ hγ
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨S, hS_meas, hS_prob, hS_close⟩ := hn₀ n hn
    refine ⟨S, hS_meas, hS_prob, fun ω hω μ hμ_min ↦ ?_⟩
    have hν_min : IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω / σ₀)) Set.univ ((μ - μ₀) / σ₀) := by
      intro ν _
      change sampleLoss ρ (ε n ω) (σHat n ω / σ₀) ((μ - μ₀) / σ₀) ≤
        sampleLoss ρ (ε n ω) (σHat n ω / σ₀) ν
      have h1 : sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) μ ≤
          sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) (μ₀ + σ₀ * ν) :=
        hμ_min (Set.mem_univ (μ₀ + σ₀ * ν))
      rw [sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) μ,
        sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) (μ₀ + σ₀ * ν),
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
    have hlt := hS_close ω hω ((μ - μ₀) / σ₀) hν_min
    rwa [abs_div, abs_of_pos hσ₀, div_lt_div_iff_of_pos_right hσ₀] at hlt
  exact ⟨hpart1, tendstoInProb_of_part1_and_measurable_min hpart1
    (exists_measurable_min_affine hρ μ₀ σ₀ hε_meas hσ_meas)⟩

/-- Known-scale Closeness and Consistency Theorem: under verbatim
`IsAssumpConsistency` without `IsWellSeparatedSampleLoss`, when the scale is known
(`σHat n ω = σ₀ * ς`), all global minimizers concentrate near `μ₀` on high-probability measurable
sets and a measurable consistent minimizer sequence exists. -/
theorem mEstimator_consistent_of_known_scale
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar : ℝ} (μ₀ : ℝ) {σ₀ ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam : 1 / (2 - rhoTilde ς / ρStar) < lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hknown : ∀ n ω, σHat n ω = σ₀ * ς)
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hcons : IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς) :
    (∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          |μ - μ₀| < δ) ∧
    (∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω)) ∧
      TendstoInProb P μHat μ₀) := by
  have hς : 0 < ς := hbdd.1
  obtain ⟨hout_tend, _, hmin_tend⟩ :=
    isAssumpConsistency_iff.mp (isAssumpConsistency_normalized hσ₀ hcons)
  have hσ'_eq (n : ℕ) (ω : Ω n) : σHat n ω / σ₀ = ς := by
    rw [hknown n ω, mul_div_cancel_left₀ _ hσ₀.ne']
  have hbdd_part1 := (mEstimator_bounded_normalized hρ hζ hε_meas
    (fun n ↦ (hσ_meas n).div_const σ₀) (isAssumpBoundedness_normalized hσ₀.ne' hbdd)
    (Or.inr ⟨rfl, hlam⟩)).1
  have hpart1 : ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧ ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          |μ - μ₀| < δ := by
    intro δ hδ γ hγ
    let δ' : ℝ := δ / σ₀; have hδ' : 0 < δ' := div_pos hδ hσ₀
    obtain ⟨B₀, _, n_bdd, hn_bdd⟩ := hbdd_part1 (γ / 3) (by positivity)
    let B : ℝ := max B₀ δ'; let M_out : ℝ := (B + ς * xStar) ^ 2
    let E_min_bad (n : ℕ) : Set (Ω n) := {ω | ∃ μ : ℝ,
      IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς))) Set.univ μ ∧ δ' ≤ |μ - 0|}
    have hM_ev := (tendsto_measureReal_zero (hout_tend M_out)).eventually
      (gt_mem_nhds (by positivity : 0 < γ / 3))
    have hmin_ev := (tendsto_measureReal_zero (hmin_tend δ' hδ')).eventually
      (gt_mem_nhds (by positivity : 0 < γ / 3))
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hζ.eventually_nonempty.and (hM_ev.and hmin_ev))
    refine ⟨max n_bdd n₁, fun n hn ↦ ?_⟩
    obtain ⟨S₀, hS₀_meas, hS₀_prob, hS₀_bdd⟩ := hn_bdd n ((le_max_left _ _).trans hn)
    obtain ⟨_, hM_n, hmin_n⟩ := hn₁ n ((le_max_right _ _).trans hn)
    let E_out : Set (Ω n) := {ω | ∀ j ∉ ζ n, M_out < (ε n ω j) ^ 2}
    let E_min : Set (Ω n) := (toMeasurable (P n) (E_min_bad n))ᶜ
    have hE_out_meas : MeasurableSet E_out := by
      have heq : E_out = ⋂ (j : Fin n) (_ : j ∉ ζ n), {ω | M_out < (ε n ω j) ^ 2} := by
        ext ω; simp [E_out]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt measurable_const (((measurable_pi_apply j).comp (hε_meas n)).pow_const 2)
    let S : Set (Ω n) := S₀ ∩ E_out ∩ E_min
    have hS_meas : MeasurableSet S := (hS₀_meas.inter hE_out_meas).inter
      (measurableSet_toMeasurable (P n) _).compl
    have hS_compl : (P n).real Sᶜ < γ := by
      have hsub : Sᶜ ⊆ S₀ᶜ ∪ E_outᶜ ∪ E_minᶜ := fun ω hω ↦ by
        simp only [S, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and] at hω ⊢; tauto
      have hc1 := compl_lt_of_one_sub_lt hS₀_meas hS₀_prob
      have hc2 : (P n).real E_outᶜ < γ / 3 := by
        rwa [show E_outᶜ = {ω | ∃ j ∉ ζ n, (ε n ω j) ^ 2 ≤ M_out} by ext ω; simp [E_out]]
      have hc3 : (P n).real E_minᶜ < γ / 3 := by
        rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hmin_n
      have h1 := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
      have h2 := measureReal_union_le (μ := P n) S₀ᶜ E_outᶜ
      linarith
    refine ⟨S, hS_meas, one_sub_lt_of_compl_lt hS_meas hS_compl,
      fun ω ⟨⟨hωS₀, hωout⟩, hωmin⟩ μ hμ_min ↦ ?_⟩
    let ν : ℝ := (μ - μ₀) / σ₀
    have hν_min : IsMinOn (sampleLoss ρ (ε n ω) ς) Set.univ ν := fun m _ ↦ by
      change sampleLoss ρ (ε n ω) ς ν ≤ sampleLoss ρ (ε n ω) ς m
      have h1 : sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) μ ≤
          sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) (μ₀ + σ₀ * m) :=
        hμ_min (Set.mem_univ (μ₀ + σ₀ * m))
      rw [sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) μ,
        sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) (μ₀ + σ₀ * m),
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne', hσ'_eq n ω] at h1; exact h1
    have hν_le_B : |ν| ≤ B := (hS₀_bdd ω hωS₀ ν (by rwa [hσ'_eq n ω])).trans (le_max_left _ _)
    have hgood_min : IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς)))
        Set.univ ν := fun m _ ↦ by
      change ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - ν) / (1 * ς)) ≤
        ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς))
      simp only [zero_add, one_mul]
      have hL_ν := sampleLoss_eq_good_add_outlier_const hρ (ε n ω) hς hν_le_B hωout
      have hL_m_le : sampleLoss ρ (ε n ω) ς m ≤
          (∑ i ∈ ζ n, ρ ((ε n ω i - m) / ς)) + ((ζ n)ᶜ.card : ℝ) * ρStar := by
        rw [sampleLoss_apply, ← Finset.sum_add_sum_compl (ζ n)]; gcongr
        calc ∑ j ∈ (ζ n)ᶜ, ρ ((ε n ω j - m) / ς)
            ≤ ∑ _j ∈ (ζ n)ᶜ, ρStar :=
              Finset.sum_le_sum fun j _ ↦ hρ.le_rhoStar_of_psiStar_eq_zero rfl _
          _ = ((ζ n)ᶜ.card : ℝ) * ρStar := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle : sampleLoss ρ (ε n ω) ς ν ≤ sampleLoss ρ (ε n ω) ς m := hν_min (Set.mem_univ m)
      rw [hL_ν] at hle; linarith
    have hν_lt : |ν| < δ' := by
      by_contra hge; push Not at hge
      exact hωmin (subset_toMeasurable (P n) (E_min_bad n) ⟨ν, hgood_min, by simpa using hge⟩)
    dsimp only [ν, δ'] at hν_lt
    rwa [abs_div, abs_of_pos hσ₀, div_lt_div_iff_of_pos_right hσ₀] at hν_lt
  exact ⟨hpart1, tendstoInProb_of_part1_and_measurable_min hpart1
    (exists_measurable_min_affine hρ μ₀ σ₀ hε_meas hσ_meas)⟩

end ConsistencyTheorem

/-! ### Deriving `IsWellSeparatedSampleLoss` from `IsAssumpDistribution` -/

section WellSeparatedFromDistribution

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

private lemma clt_iid_finset_sum [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mean : ∫ x, f x ∂Q = 0)
    (hf_sq : ∫ x, (f x) ^ 2 ∂Q = 1) :
    TendstoInDistribution (fun n ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  have hsum_eq (n : ℕ) : (fun ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i)) =
      fun ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i : ζ n, f (ε n ω i.1) := by
    ext ω; rw [Finset.sum_coe_sort (ζ n) (fun i ↦ f (ε n ω i))]
  have hae (n : ℕ) : AEMeasurable (fun ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i))
      (P n) := by
    rw [hsum_eq n]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      hf_meas.comp_aemeasurable (hlaw n i).aemeasurable).const_mul _
  refine ⟨hae, aemeasurable_id, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_⟩
  have hchar (n : ℕ) :
      charFun ((P n).map (fun ω ↦ (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i))) t =
        (charFun (Q.map f) ((√((ζ n).card : ℝ))⁻¹ * t)) ^ (ζ n).card := by
    rw [hsum_eq n, charFun_map_mul_comp]
    · have hind_f : iIndepFun (fun (i : ζ n) ω ↦ f (ε n ω i.1)) (P n) :=
        (hind n).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
      have hprod := congrFun (hind_f.charFun_map_fun_sum_eq_prod
        fun i ↦ hf_meas.comp_aemeasurable (hlaw n i).aemeasurable) ((√((ζ n).card : ℝ))⁻¹ * t)
      have hmap_eq (i : ζ n) : (P n).map (f ∘ fun ω ↦ ε n ω i.1) = Q.map f := by
        rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable (hlaw n i).aemeasurable,
          (hlaw n i).map_eq]
      simp only [Function.comp_apply] at hprod
      rw [hprod]
      simp only [Finset.prod_apply, hmap_eq, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        hf_meas.comp_aemeasurable (hlaw n i).aemeasurable
  have hcomp := (tendsto_charFun_inv_sqrt_mul_pow (P := Q) (X := f)
    hf_meas.aemeasurable hf_mean hf_sq t).comp hζ.tendsto_card
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul, ← neg_div]
  exact hcomp.congr fun n ↦ (hchar n).symm

private lemma uniform_wlln_on_Icc [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    {ρ : ℝ → ℝ} {xStar ρStar ς : ℝ} (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hς : 0 < ς)
    {C : ℝ} (hC : 0 < C) (hlip : ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ C * |x₁ - x₂|)
    {B : ℝ} (hB : 0 < B) :
    ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ μ ∈ Set.Icc (-B) B,
      η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / ς) -
        ∫ x, ρ ((x - μ) / ς) ∂Q|}) atTop (𝓝 0) := by
  intro η hη
  let L : ℝ := C / ς; have hL : 0 < L := div_pos hC hς
  let r : ℝ := η / (3 * L); have hr : 0 < r := by positivity
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (2 * B / r)
  let k : ℕ := max N 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hstep : 2 * B / (k : ℝ) < r :=
    (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
      |>.trans_eq (mul_comm _ _))
  let grid : Fin (k + 1) → ℝ := fun j ↦ -B + (j : ℝ) * (2 * B / (k : ℝ))
  have hgrid_cover (μ : ℝ) (hμ : μ ∈ Set.Icc (-B) B) : ∃ j : Fin (k + 1), |μ - grid j| ≤ r := by
    have hstep_pos : 0 < 2 * B / (k : ℝ) := by positivity
    have hnonneg : 0 ≤ (μ + B) / (2 * B / (k : ℝ)) := div_nonneg (by linarith [hμ.1]) hstep_pos.le
    refine ⟨⟨min k ⌊(μ + B) / (2 * B / (k : ℝ))⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
    dsimp only [grid]
    by_cases hfl : ⌊(μ + B) / (2 * B / (k : ℝ))⌋₊ ≤ k
    · rw [min_eq_right hfl]
      have hlo' := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hnonneg)
      have hhi' := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((μ + B) / (2 * B / (k : ℝ))))
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hstep.le
    · rw [min_eq_left (le_of_not_ge hfl), mul_div_cancel₀ _ hk_pos.ne']
      have hgt := (lt_div_iff₀ hstep_pos).mp
        ((Nat.cast_lt.mpr (not_le.mp hfl)).trans_le (Nat.floor_le hnonneg))
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hgt; linarith [hμ.2]
  have hgrid_tend (j : Fin (k + 1)) :
      Tendsto (fun n ↦ P n {ω | η / 3 ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ ((ε n ω i - grid j) / ς) - ∫ x, ρ ((x - grid j) / ς) ∂Q|}) atTop (𝓝 0) :=
    chebyshev_iid_avg_tendstoInProb hζ hind hlaw
      (hρ.continuous.measurable.comp ((measurable_id.sub_const _).div_const _))
      (MemLp.of_bound (hρ.continuous.measurable.comp
        ((measurable_id.sub_const _).div_const _)).aestronglyMeasurable ρStar
        (ae_of_all _ fun x ↦ by
          change |ρ ((x - grid j) / ς)| ≤ ρStar
          rw [abs_of_nonneg (hρ.nonneg _)]
          exact hρ.le_rhoStar_of_psiStar_eq_zero rfl _)) (η / 3) (by positivity)
  have hsum_tend : Tendsto (fun n ↦ ∑ j : Fin (k + 1), P n {ω | η / 3 ≤ |((ζ n).card : ℝ)⁻¹ *
      ∑ i ∈ ζ n, ρ ((ε n ω i - grid j) / ς) - ∫ x, ρ ((x - grid j) / ς) ∂Q|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun j _ ↦ hgrid_tend j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ bot_le) (hζ.eventually_nonempty.mono fun n hζ_ne ↦ ?_)
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_iUnion_fintype_le _ _)
  obtain ⟨μ, hμ, hη_le⟩ := hω; obtain ⟨j, hj⟩ := hgrid_cover μ hμ
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩; rw [Set.mem_ofPred_eq]
  have hLr : L * |μ - grid j| ≤ η / 3 :=
    (mul_le_mul_of_nonneg_left hj hL.le).trans_eq (by dsimp [r]; field_simp [hL.ne'])
  have hpt (x : ℝ) : |ρ ((x - μ) / ς) - ρ ((x - grid j) / ς)| ≤ L * |μ - grid j| := by
    have h1 := hlip ((x - μ) / ς) ((x - grid j) / ς)
    rw [show (x - μ) / ς - (x - grid j) / ς = -(μ - grid j) / ς by ring,
      abs_div, abs_neg, abs_of_pos hς] at h1
    exact h1.trans_eq (by dsimp [L]; ring)
  have havg_lip : |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / ς) -
      ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - grid j) / ς)| ≤ η / 3 := by
    have hh_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    have h1 : |∑ i ∈ ζ n, (ρ ((ε n ω i - μ) / ς) - ρ ((ε n ω i - grid j) / ς))| ≤
        ∑ _i ∈ ζ n, (L * |μ - grid j|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt (ε n ω i))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact ((mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hh_pos.ne' _)).trans hLr
  have hint_lip : |∫ x, ρ ((x - μ) / ς) ∂Q - ∫ x, ρ ((x - grid j) / ς) ∂Q| ≤ η / 3 := by
    have hint (m : ℝ) : Integrable (fun x ↦ ρ ((x - m) / ς)) Q := Integrable.of_bound
      (hρ.continuous.measurable.comp ((measurable_id.sub_const _).div_const _)).aestronglyMeasurable
      ρStar (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
        exact hρ.le_rhoStar_of_psiStar_eq_zero rfl _)
    rw [← integral_sub (hint μ) (hint (grid j)), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono ((hint μ).sub (hint (grid j))).norm (integrable_const (η / 3))
      fun x ↦ (Real.norm_eq_abs _).trans_le ((hpt x).trans hLr)
  have h1 := abs_sub_le (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / ς))
    (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - grid j) / ς)) (∫ x, ρ ((x - μ) / ς) ∂Q)
  have h2 := abs_sub_le (((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - grid j) / ς))
    (∫ x, ρ ((x - grid j) / ς) ∂Q) (∫ x, ρ ((x - μ) / ς) ∂Q)
  rw [abs_sub_comm (∫ x, ρ ((x - grid j) / ς) ∂Q)] at h2; linarith

private lemma eq_half_of_loss_eq_and_deriv2_ne_zero {ρ : ℝ → ℝ} {xStar ρStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hdiff : ContDiff ℝ 2 ρ) {d u : ℝ} (hd : d ≠ 0)
    (heq : ρ (u - d) = ρ u) (h2 : deriv (deriv ρ) u ≠ 0) : u = d / 2 := by
  have hρ_diff : Differentiable ℝ ρ := hdiff.differentiable (by decide)
  have hρ'_diff : Differentiable ℝ (deriv ρ) := hdiff.differentiable_deriv_two
  have hcont2 : Continuous (deriv (deriv ρ)) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) ρ from hdiff)).2.2).continuous_deriv
      (le_refl 1)
  have hderiv2_zero_of_abs_lt {a b : ℝ} (hab : |a| < |b|) (hρ_eq : ρ a = ρ b) :
      deriv (deriv ρ) a = 0 ∧ deriv (deriv ρ) b = 0 := by
    have hconst {z : ℝ} (hza : |a| ≤ |z|) (hzb : |z| ≤ |b|) : ρ z = ρ a := by
      have h1 : ρ a ≤ ρ z := by
        rw [← hρ.apply_abs a, ← hρ.apply_abs z]
        exact hρ.monotoneOn_Ici (abs_nonneg a) (abs_nonneg z) hza
      have h2 : ρ z ≤ ρ b := by
        rw [← hρ.apply_abs z, ← hρ.apply_abs b]
        exact hρ.monotoneOn_Ici (abs_nonneg z) (abs_nonneg b) hzb
      linarith
    have hderiv_Ioo : ∀ t ∈ Set.Ioo |a| |b|, deriv ρ t = 0 := fun t ht ↦ by
      have hev : ρ =ᶠ[𝓝 t] fun _ ↦ ρ a := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun z hz ↦ hconst (hz.1.le.trans (le_abs_self z))
          (by rw [abs_of_nonneg ((abs_nonneg a).trans hz.1.le)]; exact hz.2.le)
      rw [hev.deriv_eq, deriv_const]
    have hderiv2_Ioo : ∀ t ∈ Set.Ioo |a| |b|, deriv (deriv ρ) t = 0 := fun t ht ↦ by
      have hev : deriv ρ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun z hz ↦ hderiv_Ioo z hz
      rw [hev.deriv_eq, deriv_const]
    have hclosed : IsClosed {t : ℝ | deriv (deriv ρ) t = 0} := isClosed_eq hcont2 continuous_const
    have hcl_sub : Set.Icc |a| |b| ⊆ {t : ℝ | deriv (deriv ρ) t = 0} := by
      rw [← closure_Ioo hab.ne]; exact hclosed.closure_subset_iff.mpr fun t ht ↦ hderiv2_Ioo t ht
    have h2_even (x : ℝ) : deriv (deriv ρ) (-x) = deriv (deriv ρ) x := by
      have h1 (y : ℝ) : deriv ρ (-y) = -deriv ρ y := by
        have hc : HasDerivAt (fun t ↦ ρ (-t)) (deriv ρ (-y) * (-1)) y :=
          (hρ_diff (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
        rw [show (fun t ↦ ρ (-t)) = ρ from funext hρ.even] at hc
        linarith [hc.deriv]
      have hc2 : HasDerivAt (fun t ↦ deriv ρ (-t)) (deriv (deriv ρ) (-x) * (-1)) x :=
        (hρ'_diff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
      rw [show (fun t ↦ deriv ρ (-t)) = fun t ↦ -deriv ρ t from funext h1] at hc2
      linarith [hc2.unique (hρ'_diff x).hasDerivAt.neg]
    have h2_abs (x : ℝ) : deriv (deriv ρ) |x| = deriv (deriv ρ) x :=
      (le_total 0 x).elim (fun hx ↦ by rw [abs_of_nonneg hx])
        (fun hx ↦ by rw [abs_of_nonpos hx, h2_even])
    exact ⟨h2_abs a ▸ hcl_sub (Set.left_mem_Icc.mpr hab.le),
      h2_abs b ▸ hcl_sub (Set.right_mem_Icc.mpr hab.le)⟩
  rcases lt_trichotomy |u - d| |u| with hlt | habs_eq | hgt
  · exact absurd (hderiv2_zero_of_abs_lt hlt heq).2 h2
  · rcases abs_eq_abs.mp habs_eq with hpos | hneg
    · exact absurd (by linarith : d = 0) hd
    · linarith
  · exact absurd (hderiv2_zero_of_abs_lt hgt heq.symm).1 h2

private lemma second_order_bound_at_min {ρ : ℝ → ℝ} (hdiff : ContDiff ℝ 2 ρ)
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hbound2 : ∀ x, |deriv (deriv ρ) x| ≤ M₂)
    {n : ℕ} (ζ : Finset (Fin n)) (e : Fin n → ℝ) {ς μ : ℝ} (hς : 0 < ς)
    (hmin : IsMinOn (fun m ↦ ∑ i ∈ ζ, ρ ((e i - m) / ς)) Set.univ μ) :
    |(∑ i ∈ ζ, ρ ((e i - μ) / ς)) - ∑ i ∈ ζ, ρ (e i / ς)| ≤
      (ζ.card : ℝ) * M₂ * (μ / ς) ^ 2 := by
  have hρ_diff : Differentiable ℝ ρ := hdiff.differentiable (by decide)
  have hfoc := sum_deriv_eq_zero_of_isLocalMin hρ_diff ζ e hς.ne' (hmin.isLocalMin Filter.univ_mem)
  have hterm (i : Fin n) :
      |ρ (e i / ς) - ρ ((e i - μ) / ς) - deriv ρ ((e i - μ) / ς) * (μ / ς)| ≤ M₂ * (μ / ς) ^ 2 := by
    obtain ⟨c, hc_dist, hc_eq⟩ := exists_mvt_between hρ_diff ((e i - μ) / ς) (e i / ς)
    rw [show e i / ς - (e i - μ) / ς = μ / ς by ring] at hc_dist hc_eq
    rw [hc_eq, ← sub_mul, abs_mul]
    obtain ⟨d, _, hd_eq⟩ := exists_mvt_between hdiff.differentiable_deriv_two ((e i - μ) / ς) c
    rw [hd_eq, abs_mul]
    calc |deriv (deriv ρ) d| * |c - (e i - μ) / ς| * |μ / ς|
        ≤ M₂ * |μ / ς| * |μ / ς| := mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound2 d) hc_dist (abs_nonneg _) hM₂) (abs_nonneg _)
      _ = M₂ * (μ / ς) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hsum_eq : (∑ i ∈ ζ, ρ (e i / ς)) - ∑ i ∈ ζ, ρ ((e i - μ) / ς) =
      ∑ i ∈ ζ, (ρ (e i / ς) - ρ ((e i - μ) / ς) - deriv ρ ((e i - μ) / ς) * (μ / ς)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hfoc, zero_mul, sub_zero]
  rw [abs_sub_comm, hsum_eq]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private lemma isWellSeparatedSampleLoss_normalized_of_distribution
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {xStar ρStar ς lam Vς : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hζ : IsContaminationIndexSeq ζ lam)
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ 1 ς rhoTilde)
    (hdist : IsAssumpDistribution P ε σHat ζ ρ 0 1 ς Vς) :
    IsWellSeparatedSampleLoss P ε ζ ρ 0 1 ς := by
  have hς : 0 < ς := hbdd.1
  obtain ⟨hVς, _, ⟨Q, hQ_prob, hind, hlaw, _, hcurv_pos, _, hcross_zero⟩,
    ⟨hdiff2, _⟩, ⟨μHatZeta, hμZ_meas, hμZ_min, hμZ_clt, _⟩⟩ := isAssumpDistribution_iff.mp hdist
  obtain ⟨⟨M₁, hM₁_pos, hbound1⟩, ⟨M₂, hM₂_pos, hbound2⟩⟩ :=
    exists_abs_deriv_bounds_redescending hρ hdiff2
  have hρ_lip : ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ M₁ * |x₁ - x₂| := fun x₁ x₂ ↦ by
    obtain ⟨c, _, hc_eq⟩ := exists_mvt_between (hdiff2.differentiable (by decide)) x₂ x₁
    rw [hc_eq, abs_mul]; exact mul_le_mul_of_nonneg_right (hbound1 c) (abs_nonneg _)
  let m : ℝ → ℝ := fun μ ↦ ∫ x, ρ ((x - μ) / ς) ∂Q
  have hm_int (μ : ℝ) : Integrable (fun x ↦ ρ ((x - μ) / ς)) Q := Integrable.of_bound
    (hρ.continuous.measurable.comp ((measurable_id.sub_const _).div_const _)).aestronglyMeasurable
    ρStar (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
      exact hρ.le_rhoStar_of_psiStar_eq_zero rfl _)
  have hm_cont : Continuous m := Metric.continuous_iff.mpr fun μ ε' hε' ↦
    ⟨ε' * ς / (M₁ + 1), by positivity, fun ν hν ↦ by
      rw [Real.dist_eq] at hν ⊢; dsimp only [m]
      rw [← integral_sub (hm_int ν) (hm_int μ), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hle : ∫ x, ‖ρ ((x - ν) / ς) - ρ ((x - μ) / ς)‖ ∂Q ≤ ∫ _x, ((M₁ / ς) * |ν - μ|) ∂Q :=
        integral_mono ((hm_int ν).sub (hm_int μ)).norm (integrable_const _) fun x ↦ by
          rw [Real.norm_eq_abs]
          have h1 := hρ_lip ((x - ν) / ς) ((x - μ) / ς)
          rw [show (x - ν) / ς - (x - μ) / ς = -(ν - μ) / ς by ring,
            abs_div, abs_neg, abs_of_pos hς] at h1
          exact h1.trans_eq (by ring)
      simp only [integral_const, probReal_univ, one_smul] at hle
      have h2 : (M₁ / ς) * (ε' * ς / (M₁ + 1)) = (M₁ / (M₁ + 1)) * ε' := by
        field_simp [hς.ne', (by positivity : M₁ + 1 ≠ 0)]
      have h3 : M₁ / (M₁ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one M₁)
      nlinarith [div_pos hM₁_pos hς]⟩
  have hμZ_sqrt_bdd : BoundedInProb P (fun n ω ↦ √((ζ n).card : ℝ) * μHatZeta n ω) := by
    have hV_ne : Real.toNNReal (1 ^ 2 * Vς) ≠ 0 := by
      rw [one_pow, one_mul, ne_eq, Real.toNNReal_eq_zero]; linarith
    exact boundedInProb_of_tendstoInDistribution_gaussian hV_ne
      (fun n ↦ (hμZ_meas n).const_mul _) (by simpa only [sub_zero] using hμZ_clt)
  have hμZ_zero : TendstoInProb P μHatZeta 0 :=
    ((tendstoInProb_const_seq (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      hζ.tendsto_card_real))).mul_boundedInProb hμZ_sqrt_bdd).congr'
      (hζ.eventually_nonempty.mono fun n hζ_ne ↦ ae_of_all _ fun ω ↦ by
        have hh_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
        simp only [Function.comp_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne', one_mul])
  have hm_strict_min : ∀ μ₁ ≠ 0, m 0 < m μ₁ := by
    intro μ₁ hμ₁_ne
    have hm_le : m 0 ≤ m μ₁ := by
      by_contra hlt; push Not at hlt
      let η : ℝ := (m 0 - m μ₁) / 3; have hη : 0 < η := by positivity
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hm_cont.continuousAt (x := 0)) η hη
      let B : ℝ := max (|μ₁| + 1) (δ + 1)
      have hev1 := (uniform_wlln_on_Icc hζ hind hlaw hρ hς hM₁_pos hρ_lip (by positivity : 0 < B)
        η hη).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)))
      have hev2 := (hμZ_zero δ hδ).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)))
      obtain ⟨n, _, hn1, hn2⟩ := (hζ.eventually_nonempty.and (hev1.and hev2)).exists
      obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ({ω | ∃ μ ∈ Set.Icc (-B) B, η ≤ |((ζ n).card : ℝ)⁻¹ *
            ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / ς) - m μ|} ∪ {ω | δ ≤ |μHatZeta n ω - 0|}) := by
        by_contra hfor; push Not at hfor
        have h1 : (1 : ℝ≥0∞) ≤ P n {ω | ∃ μ ∈ Set.Icc (-B) B, η ≤ |((ζ n).card : ℝ)⁻¹ *
              ∑ i ∈ ζ n, ρ ((ε n ω i - μ) / ς) - m μ|} +
            P n {ω | δ ≤ |μHatZeta n ω - 0|} := by
          rw [← measure_univ (μ := P n), ← Set.eq_univ_iff_forall.mpr hfor]
          exact measure_union_le _ _
        have hlt1 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) < 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
        exact not_lt_of_ge h1 ((ENNReal.add_lt_add hn1 hn2).trans hlt1)
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le,
        sub_zero] at hω
      have hclose_μZ := abs_lt.mp (hω.1 (μHatZeta n ω)
        (abs_le.mp (hω.2.le.trans (by dsimp [B]; linarith [le_max_right (|μ₁| + 1) (δ + 1)]))))
      have hclose_μ₁ := abs_lt.mp (hω.1 μ₁
        (abs_le.mp (by dsimp [B]; linarith [le_max_left (|μ₁| + 1) (δ + 1)])))
      have hm_μZ : |m (μHatZeta n ω) - m 0| < η := by
        rw [← Real.dist_eq]; exact hδ_cont (by rw [Real.dist_eq, sub_zero]; exact hω.2)
      have hmin_avg : ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - μHatZeta n ω) / ς) ≤
          ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((ε n ω i - μ₁) / ς) := by
        have hmin0 : ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μHatZeta n ω) / (1 * ς)) ≤
            ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μ₁) / (1 * ς)) := hμZ_min n ω (Set.mem_univ μ₁)
        simp only [zero_add, one_mul] at hmin0
        exact mul_le_mul_of_nonneg_left hmin0 (inv_nonneg.mpr (Nat.cast_nonneg _))
      dsimp only [η] at hclose_μZ hclose_μ₁ hm_μZ; linarith [(abs_lt.mp hm_μZ).1]
    rcases lt_or_eq_of_le hm_le with hlt | heq_m
    · exact hlt
    · exfalso
      let Δ : ℝ → ℝ := fun x ↦ ρ ((x - μ₁) / ς) - ρ (x / ς)
      have hΔ_meas : Measurable Δ :=
        (hρ.continuous.measurable.comp ((measurable_id.sub_const _).div_const _)).sub
          (hρ.continuous.measurable.comp (measurable_id.div_const _))
      have hΔ_mean : ∫ x, Δ x ∂Q = 0 := by
        dsimp only [Δ]
        rw [integral_sub (hm_int μ₁) (by simpa [sub_zero] using hm_int 0)]
        have h0 : ∫ x, ρ (x / ς) ∂Q = m 0 := by simp [m]
        rw [h0]; change m μ₁ - m 0 = 0; linarith
      have hΔ_sq_int : Integrable (fun x ↦ (Δ x) ^ 2) Q := Integrable.of_bound
        (hΔ_meas.pow_const 2).aestronglyMeasurable (ρStar ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;>
            linarith [hρ.nonneg ((x - μ₁) / ς), hρ.le_rhoStar_of_psiStar_eq_zero rfl ((x - μ₁) / ς),
              hρ.nonneg (x / ς), hρ.le_rhoStar_of_psiStar_eq_zero rfl (x / ς)])
      let σ2 : ℝ := ∫ x, (Δ x) ^ 2 ∂Q
      have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun x ↦ sq_nonneg (Δ x)
      rcases eq_or_lt_of_le hσ2_nn with hσ2_zero | hσ2_pos
      · have hΔ_ae : (fun x ↦ (Δ x) ^ 2) =ᵐ[Q] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (Δ x)) hΔ_sq_int).mp hσ2_zero.symm
        have hlin_ae : ∀ᵐ x ∂Q,
            x * deriv (deriv ρ) (x / ς) = (μ₁ / 2) * deriv (deriv ρ) (x / ς) := by
          filter_upwards [hΔ_ae] with x hx
          by_cases h2 : deriv (deriv ρ) (x / ς) = 0
          · simp [h2]
          · have hρ_eq : ρ (x / ς - μ₁ / ς) = ρ (x / ς) := by
              rw [← sub_div]; linarith [sq_eq_zero_iff.mp hx]
            have hu := eq_half_of_loss_eq_and_deriv2_ne_zero hρ hdiff2 (div_ne_zero hμ₁_ne hς.ne')
              hρ_eq h2
            rw [show x = μ₁ / 2 by field_simp [hς.ne'] at hu; linarith]
        have hint_eq := (integral_congr_ae hlin_ae).trans (integral_const_mul _ _)
        rw [hcross_zero] at hint_eq
        exact mul_ne_zero (div_ne_zero hμ₁_ne two_ne_zero) hcurv_pos.ne' hint_eq.symm
      · let σ : ℝ := √σ2; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
        let f : ℝ → ℝ := fun x ↦ Δ x / σ
        have hf_mean : ∫ x, f x ∂Q = 0 := by
          dsimp only [f]; rw [integral_div, hΔ_mean, zero_div]
        have hf_sq : ∫ x, (f x) ^ 2 ∂Q = 1 := by
          dsimp only [f]; simp_rw [div_pow]
          rw [integral_div, Real.sq_sqrt hσ2_pos.le, div_self hσ2_pos.ne']
        have hclt := clt_iid_finset_sum hζ hind hlaw (hΔ_meas.div_const σ) hf_mean hf_sq
        have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
          one_ne_zero hclt.forall_aemeasurable HasLaw.id).mp hclt
        let p₀ : ℝ := cdf (gaussianReal 0 1) (-1)
        have hp₀_pos : 0 < p₀ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
        have hrem_zero : TendstoInProb P (fun n ω ↦ (√((ζ n).card : ℝ))⁻¹ *
            ((∑ i ∈ ζ n, ρ ((ε n ω i - μHatZeta n ω) / ς)) - ∑ i ∈ ζ n, ρ (ε n ω i / ς))) 0 := by
          have hdom_zero := (tendstoInProb_const_seq (by
            simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
              hζ.tendsto_card_real)).mul_const (M₂ / ς ^ 2))).mul_boundedInProb
            (by simpa only [sq] using hμZ_sqrt_bdd.mul hμZ_sqrt_bdd :
              BoundedInProb P (fun n ω ↦ (√((ζ n).card : ℝ) * μHatZeta n ω) ^ 2))
          intro η hη
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hdom_zero η hη)
            (Eventually.of_forall fun _ ↦ bot_le) (hζ.eventually_nonempty.mono fun n hζ_ne ↦
              measure_mono fun ω hω ↦ ?_)
          rw [Set.mem_ofPred_eq, sub_zero] at hω ⊢
          have hh_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
          have h2nd := second_order_bound_at_min hdiff2 hM₂_pos.le hbound2 (ζ n) (ε n ω) hς
            (by simpa only [zero_add, one_mul] using hμZ_min n ω)
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hω
          have hmul := mul_le_mul_of_nonneg_left h2nd
            (inv_nonneg.mpr (Real.sqrt_nonneg ((ζ n).card : ℝ)))
          refine hω.trans (hmul.trans_eq ?_)
          change (√((ζ n).card : ℝ))⁻¹ * (((ζ n).card : ℝ) * M₂ * (μHatZeta n ω / ς) ^ 2) =
            |(√((ζ n).card : ℝ))⁻¹ * (M₂ / ς ^ 2) * (√((ζ n).card : ℝ) * μHatZeta n ω) ^ 2|
          rw [abs_of_nonneg (by positivity), mul_pow, Real.sq_sqrt hh_pos.le, div_pow]; ring
        obtain ⟨n, _, hn_clt, hn_rem⟩ := (hζ.eventually_nonempty.and
          ((hpolya.eventually (gt_mem_nhds (by positivity : 0 < p₀ / 3))).and
            ((tendstoInProb_iff_measureReal.mp hrem_zero (σ / 2) (half_pos hσ_pos)).eventually
              (gt_mem_nhds (by positivity : 0 < p₀ / 3))))).exists
        have hbdd_sup : BddAbove (Set.range fun x : ℝ ↦
            |(P n).real {ω | (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) ≤ x} -
              cdf (gaussianReal 0 1) x|) :=
          ⟨2, by
            rintro _ ⟨x, rfl⟩
            have h1 : (P n).real {ω | (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) ≤ x} ≤ 1 :=
              measureReal_le_one
            have h2 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ x
            have h3 : 0 ≤ (P n).real {ω | (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) ≤ x} :=
              measureReal_nonneg
            have h4 : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ x
            exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
        have hclt_le := (le_csSup hbdd_sup ⟨-1, rfl⟩).trans_lt hn_clt
        have hsub_contrad : {ω | (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) ≤ -1} ⊆
            {ω | σ / 2 ≤ |(√((ζ n).card : ℝ))⁻¹ *
              ((∑ i ∈ ζ n, ρ ((ε n ω i - μHatZeta n ω) / ς)) -
                ∑ i ∈ ζ n, ρ (ε n ω i / ς)) - 0|} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq] at hω ⊢; rw [sub_zero]
          have hsum_f : (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, Δ (ε n ω i) ≤ -σ := by
            have h1 : (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, f (ε n ω i) =
                ((√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, Δ (ε n ω i)) / σ := by
              dsimp only [f]; rw [← Finset.sum_div]; ring
            rw [h1, div_le_iff₀ hσ_pos] at hω; linarith
          have hmin0 : ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μHatZeta n ω) / (1 * ς)) ≤
              ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μ₁) / (1 * ς)) := hμZ_min n ω (Set.mem_univ μ₁)
          simp only [zero_add, one_mul] at hmin0
          have hle_sum : (∑ i ∈ ζ n, ρ ((ε n ω i - μHatZeta n ω) / ς)) -
              ∑ i ∈ ζ n, ρ (ε n ω i / ς) ≤ ∑ i ∈ ζ n, Δ (ε n ω i) := by
            rw [show ∑ i ∈ ζ n, Δ (ε n ω i) = (∑ i ∈ ζ n, ρ ((ε n ω i - μ₁) / ς)) -
              ∑ i ∈ ζ n, ρ (ε n ω i / ς) from Finset.sum_sub_distrib _ _]; linarith
          have hle_diff :=
            (mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans hsum_f
          linarith [neg_le_abs ((√((ζ n).card : ℝ))⁻¹ *
            ((∑ i ∈ ζ n, ρ ((ε n ω i - μHatZeta n ω) / ς)) - ∑ i ∈ ζ n, ρ (ε n ω i / ς)))]
        linarith [(abs_lt.mp hclt_le).1, measureReal_mono (μ := P n) hsub_contrad]
  rw [isWellSeparatedSampleLoss_iff]; intro δ hδ B hB
  rcases lt_or_ge B δ with hB_lt | hδ_le_B
  · refine ⟨1, zero_lt_one, tendsto_const_nhds.congr fun n ↦ ?_⟩
    have hemp : {ω : Ω n | ¬ ∃ ν : ℝ, |ν - 0| < δ ∧ ∀ μ : ℝ, δ ≤ |μ - 0| → |μ - 0| ≤ B →
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - ν) / (1 * ς)) + 1 ≤
          ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - μ) / (1 * ς))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, sub_zero]
      exact ⟨0, by simpa using hδ, fun μ h1 h2 ↦ absurd (h1.trans h2) (not_le.mpr hB_lt)⟩
    rw [hemp, measure_empty]
  · let Kset : Set ℝ := Set.Icc (-B) (-δ) ∪ Set.Icc δ B
    have hK_compact : IsCompact Kset := isCompact_Icc.union isCompact_Icc
    obtain ⟨μ₀', hμ₀'_mem, hμ₀'_min⟩ :=
      hK_compact.exists_isMinOn ⟨δ, Or.inr ⟨le_rfl, hδ_le_B⟩⟩ hm_cont.continuousOn
    have hμ₀'_ne : μ₀' ≠ 0 := hμ₀'_mem.elim (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1])
    let gap : ℝ := m μ₀' - m 0; have hgap : 0 < gap := sub_pos.mpr (hm_strict_min μ₀' hμ₀'_ne)
    refine ⟨gap / 3, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (uniform_wlln_on_Icc hζ hind hlaw hρ hς hM₁_pos hρ_lip hB (gap / 3) (by positivity))
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hω ⊢; by_contra hnot; push Not at hnot
    apply hω; refine ⟨0, by simpa using hδ, fun μ hμ_ge hμ_le ↦ ?_⟩
    simp only [sub_zero, zero_add, one_mul] at hμ_ge hμ_le ⊢
    have h0_close := abs_lt.mp (hnot 0 ⟨by linarith, by linarith⟩)
    have hμ_close := abs_lt.mp (hnot μ (abs_le.mp hμ_le))
    have hμ_K : μ ∈ Kset := (le_or_gt 0 μ).elim
      (fun hnn ↦ Or.inr ⟨by rwa [abs_of_nonneg hnn] at hμ_ge, by rwa [abs_of_nonneg hnn] at hμ_le⟩)
      (fun hneg ↦ Or.inl ⟨by rw [abs_of_neg hneg] at hμ_le; linarith,
        by rw [abs_of_neg hneg] at hμ_ge; linarith⟩)
    have hm_le : m μ₀' ≤ m μ := hμ₀'_min hμ_K
    have h0_sum : ∑ i ∈ ζ n, ρ ((ε n ω i - 0) / ς) = ∑ i ∈ ζ n, ρ (ε n ω i / ς) := by simp
    rw [h0_sum] at h0_close; dsimp only [m, gap] at h0_close hμ_close hm_le ⊢; linarith

/-- Under `IsAssumpBoundedness` and `IsAssumpDistribution` for a redescending M-estimator loss
(`ψStar = 0`), the oracle sample loss automatically satisfies `IsWellSeparatedSampleLoss`. -/
theorem IsAssumpDistribution.isWellSeparatedSampleLoss
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar μ₀ σ₀ ς lam Vς : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hσ₀ : 0 < σ₀) (hζ : IsContaminationIndexSeq ζ lam)
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hdist : IsAssumpDistribution P ε σHat ζ ρ μ₀ σ₀ ς Vς) :
    IsWellSeparatedSampleLoss P ε ζ ρ μ₀ σ₀ ς :=
  (isWellSeparatedSampleLoss_normalized_iff hσ₀).mpr
    (isWellSeparatedSampleLoss_normalized_of_distribution hρ hζ
      (isAssumpBoundedness_normalized hσ₀.ne' hbdd)
      (isAssumpDistribution_normalized hσ₀ hdist))

end WellSeparatedFromDistribution

end Papers.arxiv_2502_09145

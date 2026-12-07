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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.HasLaw

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Foundations for M-Estimation Under Contamination

Core definitions, loss classes, sample objectives, robust scale estimators, and contamination model
assumptions for M-estimators under a fixed asymptotic proportion of contaminated observations
(`arXiv:2502.09145`).

## Main declarations

- **Asymptotic convergence in probability and tightness**:
  `Papers.arxiv_2502_09145.TendstoInProb`, `Papers.arxiv_2502_09145.BoundedInProb`,
  `Papers.arxiv_2502_09145.TendstoToTopInProb`, algebraic/continuous-mapping calculus,
  `TendstoInMeasure` equivalence, and `TendstoInDistribution` Slutsky helpers.
- **M-estimator loss class and concrete losses**:
  `Papers.arxiv_2502_09145.IsMEstimatorLoss`,
  `Papers.arxiv_2502_09145.medianLoss`, `Papers.arxiv_2502_09145.huberLoss`,
  `Papers.arxiv_2502_09145.tukeyLoss`
  (with `ContDiff ℝ 2`, explicit derivatives, and Lipschitz second derivative).
- **Sample loss and scale estimators**:
  `Papers.arxiv_2502_09145.sampleLoss`, `Papers.arxiv_2502_09145.sampleQuantile`,
  `Papers.arxiv_2502_09145.subsetQuantile`, `Papers.arxiv_2502_09145.sampleIQR`,
  `Papers.arxiv_2502_09145.sampleMAD`,
  `Papers.arxiv_2502_09145.normIQRConst`, `Papers.arxiv_2502_09145.normMADConst`,
  `Papers.arxiv_2502_09145.consistencyFactorIQR`,
  `Papers.arxiv_2502_09145.consistencyFactorMAD`.

## Formalization Notes

- Section 2.4 (`main.tex` line 162) writes `k = 1 / q^Φ_{1/4}` for MAD, which is negative;
  `\label{scale-consistency-factors}` (line 352) uses `k = 1 / q^Φ_{3/4}` (`normMADConst`).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Convergence in probability, boundedness in probability, and divergence to `+∞` -/

section ProbabilityConvergence

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → ℝ} {a b : ℝ}

private lemma tendsto_measure_zero_iff_measureReal [∀ n, IsFiniteMeasure (P n)]
    {E : (n : ℕ) → Set (Ω n)} :
    Tendsto (fun n ↦ P n (E n)) atTop (𝓝 0) ↔ Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ by simpa [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h, fun h ↦ ?_⟩
  have h' := ENNReal.tendsto_ofReal h; simp only [ENNReal.ofReal_zero] at h'
  exact h'.congr fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma measure_union_ennreal_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B C : Set α} {r : ℝ} (hr : 0 < r) (hsub : C ⊆ A ∪ B)
    (hA : μ A ≤ ENNReal.ofReal (r / 2)) (hB : μ B ≤ ENNReal.ofReal (r / 2)) :
    μ C ≤ ENNReal.ofReal r :=
  (measure_mono hsub).trans ((measure_union_le A B).trans <| (add_le_add hA hB).trans_eq <| by
    rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves])

private lemma tendsto_ennreal_union_of_pos {E : (n : ℕ) → Set (Ω n)}
    (h : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n ≥ N, P n (E n) ≤ ENNReal.ofReal r) :
    Tendsto (fun n ↦ P n (E n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro η hη
  by_cases htop : η = ⊤
  · exact ⟨0, fun _ _ ↦ htop ▸ le_top⟩
  obtain ⟨N, hN⟩ := h η.toReal (ENNReal.toReal_pos hη.ne' htop)
  exact ⟨N, fun n hn ↦ (hN n hn).trans_eq (ENNReal.ofReal_toReal htop)⟩

/-- Convergence in probability of `X n : Ω n → ℝ` to `a : ℝ` along `atTop`. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0)

/-- Unfolding identity for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem tendstoInProb_def (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) (a : ℝ) :
    TendstoInProb P X a =
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0) := rfl

/-- Characterization of `Papers.arxiv_2502_09145.TendstoInProb`. -/
@[simp, grind =]
theorem tendstoInProb_iff (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) (a : ℝ) :
    TendstoInProb P X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0) := Iff.rfl

/-- Strict-threshold characterization of `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem tendstoInProb_iff_lt :
    TendstoInProb P X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < |X n ω - a|}) atTop (𝓝 0) :=
  ⟨fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun _ hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω,
   fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ ↦ bot_le) fun n ↦ measure_mono fun _ hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; exact (half_lt_self hε).trans_le hω⟩

/-- Real-measure characterization of `Papers.arxiv_2502_09145.TendstoInProb` for finite measures.
Real-measure characterization of `Papers.arxiv_2502_09145.TendstoInProb` for finite measures. -/
theorem tendstoInProb_iff_measureReal [∀ n, IsFiniteMeasure (P n)] :
    TendstoInProb P X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0) := by
  simp_rw [tendstoInProb_iff, tendsto_measure_zero_iff_measureReal]

/-- Bridge between `TendstoInProb` for a constant measure `μ` and `TendstoInMeasure`. -/
theorem tendstoInProb_const_measure_iff_tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) (Z : ℕ → Ω₀ → ℝ) (c : ℝ) :
    TendstoInProb (fun _ ↦ μ) Z c ↔ TendstoInMeasure μ Z atTop (fun _ ↦ c) := by
  rw [tendstoInProb_iff, tendstoInMeasure_iff_dist]; simp only [Real.dist_eq]

/-- Constant sequences converge in probability to their constant value. -/
theorem tendstoInProb_const (P : (n : ℕ) → Measure (Ω n)) (c : ℝ) :
    TendstoInProb P (fun _ _ ↦ c) c := fun ε hε ↦
  tendsto_const_nhds.congr fun n ↦ by
    have : {ω : Ω n | ε ≤ |c - c|} = ∅ := by ext ω; simp [sub_self, abs_zero, not_le.mpr hε]
    rw [this, measure_empty]

/-- Congruence of `Papers.arxiv_2502_09145.TendstoInProb` under eventual a.e. equality. -/
theorem TendstoInProb.congr' (hXY : ∀ᶠ n in atTop, X n =ᵐ[P n] Y n)
    (hX : TendstoInProb P X a) : TendstoInProb P Y a := fun ε hε ↦
  (hX ε hε).congr' (hXY.mono fun _ hn ↦ measure_congr <| by filter_upwards [hn] with ω h; simp [h])

/-- Continuous mapping theorem for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.continuousAt {g : ℝ → ℝ} (hX : TendstoInProb P X a)
    (hg : ContinuousAt g a) : TendstoInProb P (fun n ω ↦ g (X n ω)) (g a) := by
  intro ε hε; obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX (δ / 2) (half_pos hδ))
    (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  exact not_le_of_gt (Real.dist_eq (g (X n ω)) (g a) ▸
    hδg (by rw [Real.dist_eq]; exact hlt.trans (half_lt_self hδ))) hω

/-- Sum rule for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.add (hX : TendstoInProb P X a) (hY : TendstoInProb P Y b) :
    TendstoInProb P (fun n ω ↦ X n ω + Y n ω) (a + b) := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ P n {ω | ε / 2 ≤ |X n ω - a|} + P n {ω | ε / 2 ≤ |Y n ω - b|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq] at hω; by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have htri : |(X n ω + Y n ω) - (a + b)| ≤ |X n ω - a| + |Y n ω - b| := by
    rw [show (X n ω + Y n ω) - (a + b) = (X n ω - a) + (Y n ω - b) by ring]; exact abs_add_le _ _
  linarith

/-- Negation rule for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.neg (hX : TendstoInProb P X a) : TendstoInProb P (fun n ω ↦ -X n ω) (-a) :=
  hX.continuousAt continuous_neg.continuousAt

/-- Difference rule for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.sub (hX : TendstoInProb P X a) (hY : TendstoInProb P Y b) :
    TendstoInProb P (fun n ω ↦ X n ω - Y n ω) (a - b) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication rule for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.const_mul (c : ℝ) (hX : TendstoInProb P X a) :
    TendstoInProb P (fun n ω ↦ c * X n ω) (c * a) :=
  hX.continuousAt (continuous_const.mul continuous_id).continuousAt

/-- Product rule for `Papers.arxiv_2502_09145.TendstoInProb`. -/
theorem TendstoInProb.mul (hX : TendstoInProb P X a) (hY : TendstoInProb P Y b) :
    TendstoInProb P (fun n ω ↦ X n ω * Y n ω) (a * b) := by
  intro ε hε; let M : ℝ := |a| + |b| + 1; have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M)); have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hsum : Tendsto (fun n ↦ P n {ω | δ ≤ |X n ω - a|} + P n {ω | δ ≤ |Y n ω - b|})
      atTop (𝓝 0) := by simpa only [add_zero] using (hX δ hδ).add (hY δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq] at hω; by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have hY_bdd : |Y n ω| ≤ |b| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (Y n ω) b, hnot.2.le.trans (min_le_left _ _)]
  have hprod : |X n ω * Y n ω - a * b| ≤ |X n ω - a| * |Y n ω| + |a| * |Y n ω - b| := by
    rw [show X n ω * Y n ω - a * b = (X n ω - a) * Y n ω + a * (Y n ω - b) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h1 : |X n ω - a| * |Y n ω| ≤ δ * (|b| + 1) :=
    mul_le_mul hnot.1.le hY_bdd (abs_nonneg _) hδ.le
  have h2 : |a| * |Y n ω - b| ≤ δ * |a| :=
    (mul_comm |a| _).trans_le (mul_le_mul_of_nonneg_right hnot.2.le (abs_nonneg _))
  have hδM : δ * M ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
  have hM_eq : δ * (|b| + 1) + δ * |a| = δ * M := by dsimp only [M]; ring
  linarith

/-- Inversion rule for `Papers.arxiv_2502_09145.TendstoInProb` when the limit `a ≠ 0`. -/
theorem TendstoInProb.inv (ha : a ≠ 0) (hX : TendstoInProb P X a) :
    TendstoInProb P (fun n ω ↦ (X n ω)⁻¹) a⁻¹ := hX.continuousAt (continuousAt_inv₀ ha)

/-- Quotient rule for `Papers.arxiv_2502_09145.TendstoInProb` when `b ≠ 0`. -/
theorem TendstoInProb.div (hb : b ≠ 0) (hX : TendstoInProb P X a) (hY : TendstoInProb P Y b) :
    TendstoInProb P (fun n ω ↦ X n ω / Y n ω) (a / b) := by
  simpa only [div_eq_mul_inv] using hX.mul (hY.inv hb)

/-- Boundedness in probability (`O_p(1)`) of real random variables `X n : Ω n → ℝ`. -/
def BoundedInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P n {ω | M < |X n ω|} ≤ ENNReal.ofReal ε

/-- Unfolding identity for `Papers.arxiv_2502_09145.BoundedInProb`. -/
theorem boundedInProb_def (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) :
    BoundedInProb P X =
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P n {ω | M < |X n ω|} ≤ ENNReal.ofReal ε :=
  rfl

/-- Characterization of `Papers.arxiv_2502_09145.BoundedInProb`. -/
@[simp, grind =]
theorem boundedInProb_iff (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) :
    BoundedInProb P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P n {ω | M < |X n ω|} ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Weak-threshold characterization of `Papers.arxiv_2502_09145.BoundedInProb`. -/
theorem boundedInProb_iff_le : BoundedInProb P X ↔
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P n {ω | M ≤ |X n ω|} ≤ ENNReal.ofReal ε :=
  ⟨fun h ε hε ↦ let ⟨M, _, hev⟩ := h ε hε
    ⟨M + 1, by positivity, hev.mono fun _ hn ↦ (measure_mono fun _ hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢; exact lt_of_lt_of_le (lt_add_one M) hω).trans hn⟩,
   fun h ε hε ↦ let ⟨M, hM, hev⟩ := h ε hε
    ⟨M, hM, hev.mono fun _ hn ↦ (measure_mono fun _ hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢; exact hω.le).trans hn⟩⟩

/-- Real-measure strict characterization of `Papers.arxiv_2502_09145.BoundedInProb` for finite
measures.
-/
theorem boundedInProb_iff_lt_measureReal [∀ n, IsFiniteMeasure (P n)] :
    BoundedInProb P X ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, (P n).real {ω | M < |X n ω|} < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hev⟩ := h (ε / 2) (half_pos hε)
    exact ⟨M, hM, hev.mono fun _ hn ↦ by
      rw [measureReal_def]; linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) hn]⟩
  · obtain ⟨M, hM, hev⟩ := h ε hε
    exact ⟨M, hM, hev.mono fun _ hn ↦ by
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hn.le⟩

/-- Convergence in probability implies boundedness in probability. -/
theorem TendstoInProb.boundedInProb (hX : TendstoInProb P X a) : BoundedInProb P X := fun ε hε ↦
  ⟨|a| + 1, by positivity, ((hX 1 zero_lt_one).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).mono fun n hn ↦ (measure_mono fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢
      have htri : |X n ω| ≤ |X n ω - a| + |a| := by
        simpa only [sub_add_cancel] using abs_add_le (X n ω - a) a
      linarith).trans hn.le⟩

/-- Absolute-value domination preserves `Papers.arxiv_2502_09145.BoundedInProb`. -/
theorem BoundedInProb.mono_abs (hYX : ∀ n ω, |Y n ω| ≤ |X n ω|) (hX : BoundedInProb P X) :
    BoundedInProb P Y := fun ε hε ↦
  let ⟨M, hM, hev⟩ := hX ε hε
  ⟨M, hM, hev.mono fun n hn ↦ (measure_mono fun ω hω ↦ by
    rw [mem_ofPred_eq] at hω ⊢; exact hω.trans_le (hYX n ω)).trans hn⟩

/-- Sum of two sequences bounded in probability is bounded in probability. -/
theorem BoundedInProb.add (hX : BoundedInProb P X) (hY : BoundedInProb P Y) :
    BoundedInProb P (fun n ω ↦ X n ω + Y n ω) := by
  intro ε hε; obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦
    measure_union_ennreal_le hε (fun ω hω ↦ ?_) hn₁ hn₂⟩
  rw [mem_ofPred_eq] at hω; by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
  linarith [abs_add_le (X n ω) (Y n ω)]

/-- Constant scalar multiplication preserves `Papers.arxiv_2502_09145.BoundedInProb`. -/
theorem BoundedInProb.const_mul (c : ℝ) (hX : BoundedInProb P X) :
    BoundedInProb P (fun n ω ↦ c * X n ω) := by
  rcases eq_or_ne c 0 with rfl | hc
  · intro _ _; refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have : {ω : Ω n | (1 : ℝ) < |0 * X n ω|} = ∅ := by ext ω; simp [not_lt.mpr zero_le_one]
    rw [this, measure_empty]; exact bot_le
  · intro ε hε; obtain ⟨M, hM, hev⟩ := hX ε hε
    refine ⟨|c| * M, mul_pos (abs_pos.mpr hc) hM, hev.mono fun n hn ↦
      (measure_mono fun ω hω ↦ ?_).trans hn⟩
    rw [mem_ofPred_eq, abs_mul] at hω; rw [mem_ofPred_eq]
    exact lt_of_mul_lt_mul_left hω (abs_nonneg c)

/-- Negation preserves `Papers.arxiv_2502_09145.BoundedInProb`. -/
theorem BoundedInProb.neg (hX : BoundedInProb P X) : BoundedInProb P (fun n ω ↦ -X n ω) := by
  simpa only [neg_one_mul] using hX.const_mul (-1)

/-- Difference of two sequences bounded in probability is bounded in probability. -/
theorem BoundedInProb.sub (hX : BoundedInProb P X) (hY : BoundedInProb P Y) :
    BoundedInProb P (fun n ω ↦ X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant sequences are bounded in probability. -/
theorem boundedInProb_const (P : (n : ℕ) → Measure (Ω n)) (c : ℝ) :
    BoundedInProb P (fun _ _ ↦ c) :=
  (tendstoInProb_const P c).boundedInProb

/-- Product of two sequences bounded in probability is bounded in probability. -/
theorem BoundedInProb.mul (hX : BoundedInProb P X) (hY : BoundedInProb P Y) :
    BoundedInProb P (fun n ω ↦ X n ω * Y n ω) := by
  intro ε hε; obtain ⟨M₁, hM₁, hev₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, hev₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦
    measure_union_ennreal_le hε (fun ω hω ↦ ?_) hn₁ hn₂⟩
  rw [mem_ofPred_eq, abs_mul] at hω; by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
  exact not_le_of_gt hω (mul_le_mul hmem.1 hmem.2 (abs_nonneg _) hM₁.le)

/-- Product of `o_p(1)` and `O_p(1)` is `o_p(1)`. -/
theorem TendstoInProb.mul_boundedInProb (hX : TendstoInProb P X 0) (hY : BoundedInProb P Y) :
    TendstoInProb P (fun n ω ↦ X n ω * Y n ω) 0 := by
  intro ε hε; refine tendsto_ennreal_union_of_pos fun r hr ↦ ?_
  obtain ⟨M, hM, hevY⟩ := hY (r / 2) (half_pos hr)
  have hevX : ∀ᶠ n in atTop, P n {ω | ε / M ≤ |X n ω - 0|} ≤ ENNReal.ofReal (r / 2) :=
    ((hX (ε / M) (div_pos hε hM)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hr)))).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevY.and hevX)
  refine ⟨N, fun n hn ↦ measure_union_ennreal_le hr (fun ω hω ↦ ?_) (hN n hn).1 (hN n hn).2⟩
  by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, sub_zero, abs_mul] at hmem hω
  have hmul : |X n ω| * |Y n ω| < (ε / M) * M :=
    (mul_le_mul_of_nonneg_left hmem.1 (abs_nonneg _)).trans_lt
      ((mul_lt_mul_iff_left₀ hM).mpr hmem.2)
  rw [div_mul_cancel₀ _ hM.ne'] at hmul; exact not_le_of_gt hmul hω

/-- Divergence to `+∞` in probability of real random variables `X n : Ω n → ℝ`. -/
def TendstoToTopInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | X n ω ≤ M}) atTop (𝓝 0)

/-- Unfolding identity for `Papers.arxiv_2502_09145.TendstoToTopInProb`. -/
theorem tendstoToTopInProb_def (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) :
    TendstoToTopInProb P X = ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | X n ω ≤ M}) atTop (𝓝 0) := rfl

/-- Characterization of `Papers.arxiv_2502_09145.TendstoToTopInProb`. -/
@[simp, grind =]
theorem tendstoToTopInProb_iff (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) :
    TendstoToTopInProb P X ↔ ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | X n ω ≤ M}) atTop (𝓝 0) := Iff.rfl

/-- Strict-threshold characterization of `Papers.arxiv_2502_09145.TendstoToTopInProb`. -/
theorem tendstoToTopInProb_iff_lt :
    TendstoToTopInProb P X ↔ ∀ M : ℝ, Tendsto (fun n ↦ P n {ω | X n ω < M}) atTop (𝓝 0) :=
  ⟨fun h M ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h M)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun _ hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω,
   fun h M ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (M + 1))
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun _ hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢; exact hω.trans_lt (lt_add_one M)⟩

/-- Pointwise lower domination preserves `Papers.arxiv_2502_09145.TendstoToTopInProb`. -/
theorem TendstoToTopInProb.mono (hXY : ∀ n ω, X n ω ≤ Y n ω) (hX : TendstoToTopInProb P X) :
    TendstoToTopInProb P Y := fun M ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX M) (fun _ ↦ bot_le)
    fun n ↦ measure_mono fun ω hω ↦ by rw [mem_ofPred_eq] at hω ⊢; exact (hXY n ω).trans hω

/-- Subtracting a `BoundedInProb` sequence preserves `TendstoToTopInProb`. -/
theorem TendstoToTopInProb.sub_boundedInProb (hX : TendstoToTopInProb P X)
    (hY : BoundedInProb P Y) : TendstoToTopInProb P (fun n ω ↦ X n ω - Y n ω) := by
  intro M; refine tendsto_ennreal_union_of_pos fun r hr ↦ ?_
  obtain ⟨K, _, hevY⟩ := hY (r / 2) (half_pos hr)
  have hevX : ∀ᶠ n in atTop, P n {ω | X n ω ≤ M + K} ≤ ENNReal.ofReal (r / 2) :=
    ((hX (M + K)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hr)))).mono
      fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevY.and hevX)
  refine ⟨N, fun n hn ↦ measure_union_ennreal_le hr (fun ω hω ↦ ?_) (hN n hn).1 (hN n hn).2⟩
  rw [mem_ofPred_eq] at hω; by_contra hmem
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hmem
  linarith [(abs_le.mp hmem.1).2]

/-- Adding a `BoundedInProb` sequence preserves `TendstoToTopInProb`. -/
theorem TendstoToTopInProb.add_boundedInProb (hX : TendstoToTopInProb P X)
    (hY : BoundedInProb P Y) : TendstoToTopInProb P (fun n ω ↦ X n ω + Y n ω) := by
  simpa only [sub_neg_eq_add] using hX.sub_boundedInProb hY.neg

/-- Positive scalar multiplication preserves `TendstoToTopInProb`. -/
theorem TendstoToTopInProb.const_mul_of_pos {c : ℝ} (hc : 0 < c) (hX : TendstoToTopInProb P X) :
    TendstoToTopInProb P (fun n ω ↦ c * X n ω) := fun M ↦
  (hX (M / c)).congr fun _ ↦ by
    congr 1; ext ω; simp only [mem_ofPred_eq, le_div_iff₀ hc, mul_comm]

/-- Reciprocals of a sequence diverging to `+∞` in probability converge in probability to `0`. -/
theorem TendstoToTopInProb.inv_tendstoInProb_zero (hX : TendstoToTopInProb P X) :
    TendstoInProb P (fun n ω ↦ (X n ω)⁻¹) 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX ε⁻¹) (fun _ ↦ bot_le)
    fun n ↦ measure_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq] at hω ⊢; rw [sub_zero] at hω
  rcases le_or_gt (X n ω) 0 with hle | hpos
  · exact hle.trans (inv_pos.mpr hε).le
  · rw [abs_of_pos (inv_pos.mpr hpos)] at hω; exact (le_inv_comm₀ hε hpos).mp hω

/-- Slutsky perturbation for `TendstoInProb`: `X n → Z` in distribution and `Y n - X n → 0`
in probability imply `Y n → Z` in distribution. -/
theorem tendstoInDistribution_of_tendstoInProb_sub
    {Ω' : Type*} [MeasurableSpace Ω'] [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hdiff : TendstoInProb P (fun n ω ↦ Y n ω - X n ω) 0) :
    TendstoInDistribution Y atTop Z P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge' hXZ hY fun ε hε ↦ by
    simpa only [Real.dist_eq, sub_zero] using hdiff ε hε

/-- Slutsky addition for `TendstoInDistribution` and `TendstoInProb`. -/
theorem tendstoInDistribution_add_of_tendstoInProb
    {Ω' : Type*} [MeasurableSpace Ω'] [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hYb : TendstoInProb P Y b) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) atTop (fun ω' ↦ Z ω' + b) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge continuous_add hY fun ε hε ↦ by
    simpa only [Real.dist_eq] using tendsto_measure_zero_iff_measureReal.mp (hYb ε hε)

/-- Slutsky multiplication for `TendstoInDistribution` and `TendstoInProb`. -/
theorem tendstoInDistribution_mul_of_tendstoInProb
    {Ω' : Type*} [MeasurableSpace Ω'] [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hXZ : TendstoInDistribution X atTop Z P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hYb : TendstoInProb P Y b) :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) atTop (fun ω' ↦ Z ω' * b) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge continuous_mul hY fun ε hε ↦ by
    simpa only [Real.dist_eq] using tendsto_measure_zero_iff_measureReal.mp (hYb ε hε)

/-- Slutsky division for `TendstoInDistribution` and `TendstoInProb` when `b ≠ 0`. -/
theorem tendstoInDistribution_div_of_tendstoInProb
    {Ω' : Type*} [MeasurableSpace Ω'] [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hb : b ≠ 0)
    (hXZ : TendstoInDistribution X atTop Z P P') (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hYb : TendstoInProb P Y b) :
    TendstoInDistribution (fun n ω ↦ X n ω / Y n ω) atTop (fun ω' ↦ Z ω' / b) P P' :=
  hXZ.div_of_tendsto_measure_abs_sub_ge hb hY fun ε hε ↦
    tendsto_measure_zero_iff_measureReal.mp (hYb ε hε)

end ProbabilityConvergence

/-! ### M-estimator loss class -/

section MEstimatorLoss

/-- Assumption 2.1: continuous, even loss `ρ : ℝ → ℝ` vanishing solely
at `0`, nondecreasing on `[0, ∞)`, and affine for `|x| ≥ xStar` with `ρStar > 0, ψStar ≥ 0`. -/
def IsMEstimatorLoss (ρ : ℝ → ℝ) (xStar ρStar ψStar : ℝ) : Prop :=
  0 < xStar ∧ 0 < ρStar ∧ 0 ≤ ψStar ∧ ρ 0 = 0 ∧ (∀ x ≠ 0, 0 < ρ x) ∧ Continuous ρ ∧
    (∀ x, ρ (-x) = ρ x) ∧ MonotoneOn ρ (Set.Ici 0) ∧
    (∀ x, xStar ≤ |x| → ρ x = ρStar + ψStar * (|x| - xStar))

/-- Unfolding identity for `Papers.arxiv_2502_09145.IsMEstimatorLoss`. -/
theorem isMEstimatorLoss_def (ρ : ℝ → ℝ) (xStar ρStar ψStar : ℝ) :
    IsMEstimatorLoss ρ xStar ρStar ψStar =
      (0 < xStar ∧ 0 < ρStar ∧ 0 ≤ ψStar ∧ ρ 0 = 0 ∧ (∀ x ≠ 0, 0 < ρ x) ∧ Continuous ρ ∧
        (∀ x, ρ (-x) = ρ x) ∧ MonotoneOn ρ (Set.Ici 0) ∧
        (∀ x, xStar ≤ |x| → ρ x = ρStar + ψStar * (|x| - xStar))) := rfl

/-- Characterization of `Papers.arxiv_2502_09145.IsMEstimatorLoss`. -/
@[simp, grind =]
theorem isMEstimatorLoss_iff {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ} :
    IsMEstimatorLoss ρ xStar ρStar ψStar ↔
      0 < xStar ∧ 0 < ρStar ∧ 0 ≤ ψStar ∧ ρ 0 = 0 ∧ (∀ x ≠ 0, 0 < ρ x) ∧ Continuous ρ ∧
        (∀ x, ρ (-x) = ρ x) ∧ MonotoneOn ρ (Set.Ici 0) ∧
        (∀ x, xStar ≤ |x| → ρ x = ρStar + ψStar * (|x| - xStar)) := Iff.rfl

namespace IsMEstimatorLoss

variable {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ}

/-- Positivity of `xStar`. -/
theorem xStar_pos (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : 0 < xStar := h.1
/-- Positivity of `ρStar`. -/
theorem rhoStar_pos (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : 0 < ρStar := h.2.1
/-- Nonnegativity of `ψStar`. -/
theorem psiStar_nonneg (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : 0 ≤ ψStar := h.2.2.1
/-- Vanishing of `ρ` at `0`. -/
theorem map_zero (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : ρ 0 = 0 := h.2.2.2.1
/-- Strict positivity of `ρ` away from `0`. -/
theorem pos_of_ne_zero (h : IsMEstimatorLoss ρ xStar ρStar ψStar) {x : ℝ} (hx : x ≠ 0) :
    0 < ρ x := h.2.2.2.2.1 x hx
/-- Continuity of `ρ`. -/
theorem continuous (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : Continuous ρ := h.2.2.2.2.2.1
/-- Even symmetry `ρ (-x) = ρ x`. -/
theorem even (h : IsMEstimatorLoss ρ xStar ρStar ψStar) (x : ℝ) : ρ (-x) = ρ x :=
  h.2.2.2.2.2.2.1 x
/-- Monotonicity of `ρ` on `[0, ∞)`. -/
theorem monotoneOn_Ici (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : MonotoneOn ρ (Set.Ici 0) :=
  h.2.2.2.2.2.2.2.1
/-- Tail linearity of `ρ` for `|x| ≥ xStar`. -/
theorem tail_eq (h : IsMEstimatorLoss ρ xStar ρStar ψStar) {x : ℝ} (hx : xStar ≤ |x|) :
    ρ x = ρStar + ψStar * (|x| - xStar) := h.2.2.2.2.2.2.2.2 x hx

/-- Even evaluation `ρ |x| = ρ x`. -/
theorem apply_abs (h : IsMEstimatorLoss ρ xStar ρStar ψStar) (x : ℝ) : ρ |x| = ρ x :=
  (le_total 0 x).elim (fun hx ↦ by rw [abs_of_nonneg hx]) fun hx ↦ by rw [abs_of_nonpos hx, h.even]

/-- Nonnegativity of `ρ` everywhere on `ℝ`. -/
theorem nonneg (h : IsMEstimatorLoss ρ xStar ρStar ψStar) (x : ℝ) : 0 ≤ ρ x :=
  (eq_or_ne x 0).elim (fun hx ↦ hx ▸ h.map_zero.ge) fun hx ↦ (h.pos_of_ne_zero hx).le

/-- Value of `ρ` at `xStar`. -/
theorem apply_xStar (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : ρ xStar = ρStar := by
  rw [h.tail_eq (le_abs_self xStar), abs_of_pos h.xStar_pos, sub_self, mul_zero, add_zero]

/-- On `|x| ≤ xStar`, `ρ x ≤ ρStar`. -/
theorem le_rhoStar_of_abs_le (h : IsMEstimatorLoss ρ xStar ρStar ψStar) {x : ℝ}
    (hx : |x| ≤ xStar) : ρ x ≤ ρStar := by
  rw [← h.apply_abs x, ← h.apply_xStar]; exact h.monotoneOn_Ici (abs_nonneg x) h.xStar_pos.le hx

/-- Redescending losses (`ψStar = 0`) are globally bounded above by `ρStar`. -/
theorem le_rhoStar_of_psiStar_eq_zero (h : IsMEstimatorLoss ρ xStar ρStar ψStar)
    (hψ : ψStar = 0) (x : ℝ) : ρ x ≤ ρStar :=
  (le_total |x| xStar).elim h.le_rhoStar_of_abs_le
    fun hx ↦ by rw [h.tail_eq hx, hψ, zero_mul, add_zero]

/-- Linear growth upper bound `ρ x ≤ ρStar + ψStar * |x|`. -/
theorem le_rhoStar_add_mul_abs (h : IsMEstimatorLoss ρ xStar ρStar ψStar) (x : ℝ) :
    ρ x ≤ ρStar + ψStar * |x| := by
  rcases le_total |x| xStar with hx | hx
  · exact (h.le_rhoStar_of_abs_le hx).trans
      (le_add_of_nonneg_right (mul_nonneg h.psiStar_nonneg (abs_nonneg x)))
  · rw [h.tail_eq hx]
    linarith [mul_le_mul_of_nonneg_left (sub_le_self |x| h.xStar_pos.le) h.psiStar_nonneg]

/-- Every loss satisfying `IsMEstimatorLoss` is globally uniformly continuous on `ℝ`. -/
theorem uniformContinuous (h : IsMEstimatorLoss ρ xStar ρStar ψStar) : UniformContinuous ρ := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.continuous.continuousOn :
      UniformContinuousOn ρ (Set.Icc (-xStar - 1) (xStar + 1))) ε hε
  let δ : ℝ := min 1 (min δ₀ (ε / (ψStar + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₀ (div_pos hε (by linarith [h.psiStar_nonneg])))
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩; rw [Real.dist_eq] at hxy ⊢
  have hδ_le_1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hmem (z : ℝ) (hz : |z| ≤ xStar + 1) : z ∈ Set.Icc (-xStar - 1) (xStar + 1) :=
    ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  rcases le_total |x| xStar with hx | hx <;> rcases le_total |y| xStar with hy | hy
  · exact huc_δ x (hmem x (by linarith)) y (hmem y (by linarith)) (hxy.trans_le hδ_le_δ₀)
  · exact huc_δ x (hmem x (by linarith)) y (hmem y (by
      linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm y x, hxy.trans_le hδ_le_1]))
      (hxy.trans_le hδ_le_δ₀)
  · exact huc_δ x (hmem x (by linarith [abs_sub_abs_le_abs_sub x y, hxy.trans_le hδ_le_1]))
      y (hmem y (by linarith)) (hxy.trans_le hδ_le_δ₀)
  · rw [h.tail_eq hx, h.tail_eq hy,
      show ρStar + ψStar * (|x| - xStar) - (ρStar + ψStar * (|y| - xStar)) =
        ψStar * (|x| - |y|) by ring, abs_mul, abs_of_nonneg h.psiStar_nonneg]
    have h1 : ψStar * abs (|x| - |y|) ≤ ψStar * |x - y| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) h.psiStar_nonneg
    have h2 : |x - y| < ε / (ψStar + 1) :=
      hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : ψStar * (ε / (ψStar + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith [h.psiStar_nonneg])]; linarith
    nlinarith [h.psiStar_nonneg]

end IsMEstimatorLoss

end MEstimatorLoss

/-! ### Concrete loss functions: median, Huber, and Tukey biweight -/

section ConcreteLosses

/-- Median (L¹) loss function `ρ(x) = |x|`. -/
def medianLoss (x : ℝ) : ℝ := |x|
/-- Unfolding identity for `Papers.arxiv_2502_09145.medianLoss`. -/
theorem medianLoss_def : medianLoss = fun x : ℝ ↦ |x| := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.medianLoss`. -/
@[simp, grind =] theorem medianLoss_apply (x : ℝ) : medianLoss x = |x| := rfl

/-- For `xStar > 0`, `medianLoss` satisfies `IsMEstimatorLoss medianLoss xStar xStar 1`. -/
theorem isMEstimatorLoss_medianLoss_of_pos {xStar : ℝ} (hx : 0 < xStar) :
    IsMEstimatorLoss medianLoss xStar xStar 1 := by
  refine ⟨hx, hx, zero_le_one, abs_zero, fun _ h ↦ abs_pos.mpr h, continuous_abs, abs_neg,
    fun x hx0 y _ hxy ↦ ?_, fun _ _ ↦ by simp⟩
  rw [medianLoss_apply, medianLoss_apply, abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxy)]
  exact hxy

/-- `Papers.arxiv_2502_09145.medianLoss` satisfies `IsMEstimatorLoss medianLoss 1 1 1`. -/
theorem isMEstimatorLoss_medianLoss : IsMEstimatorLoss medianLoss 1 1 1 :=
  isMEstimatorLoss_medianLoss_of_pos zero_lt_one

/-- `Papers.arxiv_2502_09145.medianLoss` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_medianLoss : LipschitzWith 1 medianLoss :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [medianLoss_apply, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-- Huber loss `ρ_c(x) = x^2 / 2` for `|x| ≤ c` and `c * (|x| - c / 2)` for `|x| > c`. -/
def huberLoss (c x : ℝ) : ℝ := if |x| ≤ c then x ^ 2 / 2 else c * (|x| - c / 2)
/-- Unfolding identity for `Papers.arxiv_2502_09145.huberLoss`. -/
theorem huberLoss_def (c : ℝ) :
    huberLoss c = fun x ↦ if |x| ≤ c then x ^ 2 / 2 else c * (|x| - c / 2) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.huberLoss`. -/
@[simp, grind =] theorem huberLoss_apply (c x : ℝ) :
    huberLoss c x = if |x| ≤ c then x ^ 2 / 2 else c * (|x| - c / 2) := rfl

private lemma huberLoss_eq_min_max (c x : ℝ) :
    huberLoss c x = (min |x| c) ^ 2 / 2 + c * max (|x| - c) 0 := by
  rw [huberLoss_apply]
  by_cases hx : |x| ≤ c
  · rw [ite_eq_left hx, min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), sq_abs, mul_zero,
      add_zero]
  · have hlt : c < |x| := not_le.mp hx
    rw [ite_eq_right hx, min_eq_right hlt.le, max_eq_left (sub_nonneg.mpr hlt.le)]; ring

/-- For `c > 0`, `huberLoss c` satisfies `IsMEstimatorLoss (huberLoss c) c (c ^ 2 / 2) c`. -/
theorem isMEstimatorLoss_huberLoss {c : ℝ} (hc : 0 < c) :
    IsMEstimatorLoss (huberLoss c) c (c ^ 2 / 2) c := by
  refine ⟨hc, by positivity, hc.le, by simp [hc.le], fun x hx ↦ ?_, ?_, fun x ↦ by simp [abs_neg],
    fun x hx0 y _ hxy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [huberLoss_apply]; split_ifs with hxc
    · exact div_pos (sq_pos_of_ne_zero hx) zero_lt_two
    · exact mul_pos hc (by linarith [not_le.mp hxc])
  · simp_rw [funext (huberLoss_eq_min_max c)]; fun_prop
  · rw [huberLoss_eq_min_max, huberLoss_eq_min_max, abs_of_nonneg hx0,
      abs_of_nonneg (hx0.trans hxy)]
    have hm1 : min x c ≤ min y c := min_le_min hxy le_rfl
    have hm2 : 0 ≤ min x c := le_min hx0 hc.le
    have hmx : c * max (x - c) 0 ≤ c * max (y - c) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy c) le_rfl) hc.le
    nlinarith
  · rw [huberLoss_apply]; rcases eq_or_lt_of_le hx with heq | hlt
    · rw [ite_eq_left heq.symm.le, ← sq_abs x, ← heq]; ring
    · rw [ite_eq_right (not_le.mpr hlt)]; ring

/-- For `c ≥ 0`, `huberLoss c` is `c`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_huberLoss {c : ℝ} (hc : 0 ≤ c) : LipschitzWith ⟨c, hc⟩ (huberLoss c) := by
  have hle_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      |huberLoss c a - huberLoss c b| ≤ c * |a - b| := by
    have hmono : huberLoss c a ≤ huberLoss c b := by
      rw [huberLoss_eq_min_max, huberLoss_eq_min_max, abs_of_nonneg ha,
        abs_of_nonneg (ha.trans hab)]
      have hm1 : min a c ≤ min b c := min_le_min hab le_rfl
      have hm2 : 0 ≤ min a c := le_min ha hc
      have hmx : max (a - c) 0 ≤ max (b - c) 0 := max_le_max (sub_le_sub_right hab c) le_rfl
      nlinarith [mul_le_mul_of_nonneg_left hmx hc]
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      huberLoss_apply, huberLoss_apply, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    by_cases ha_le : a ≤ c <;> by_cases hb_le : b ≤ c
    · rw [ite_eq_left ha_le, ite_eq_left hb_le]; nlinarith
    · rw [ite_eq_left ha_le, ite_eq_right hb_le]; nlinarith
    · exact absurd (hab.trans hb_le) ha_le
    · rw [ite_eq_right ha_le, ite_eq_right hb_le]; nlinarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; simp only [Real.dist_eq]
  have hev (z : ℝ) : huberLoss c z = huberLoss c |z| := by simp [abs_abs]
  rw [hev x, hev y]; rcases le_total |x| |y| with hxy | hyx
  · exact (hle_nn (abs_nonneg x) hxy).trans
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hc)
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact (hle_nn (abs_nonneg y) hyx).trans
      (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) hc)

/-- Tukey biweight loss `(c^2 / 6) * (1 - (1 - x^2 / c^2)^3)` for `|x| ≤ c` and `c^2 / 6` for
`|x| > c`. -/
def tukeyLoss (c x : ℝ) : ℝ := (c ^ 2 / 6) * (1 - if |x| ≤ c then (1 - x ^ 2 / c ^ 2) ^ 3 else 0)
/-- Unfolding identity for `Papers.arxiv_2502_09145.tukeyLoss`. -/
theorem tukeyLoss_def (c : ℝ) :
    tukeyLoss c = fun x ↦ (c ^ 2 / 6) * (1 - if |x| ≤ c then (1 - x ^ 2 / c ^ 2) ^ 3 else 0) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.tukeyLoss`. -/
@[simp, grind =] theorem tukeyLoss_apply (c x : ℝ) :
    tukeyLoss c x = (c ^ 2 / 6) * (1 - if |x| ≤ c then (1 - x ^ 2 / c ^ 2) ^ 3 else 0) := rfl

private lemma abs_le_iff_one_sub_sq_div_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |x| ≤ c ↔ 0 ≤ 1 - x ^ 2 / c ^ 2 := by
  rw [sub_nonneg, div_le_one (sq_pos_of_pos hc), ← sq_abs]
  exact ⟨fun h ↦ sq_le_sq' (by linarith [abs_nonneg x]) h,
    fun h ↦ (abs_le_of_sq_le_sq' h hc.le).2⟩

private lemma tukeyLoss_eq_max {c : ℝ} (hc : 0 < c) (x : ℝ) :
    tukeyLoss c x = (c ^ 2 / 6) * (1 - (max (1 - x ^ 2 / c ^ 2) 0) ^ 3) := by
  rw [tukeyLoss_apply]; by_cases hx : |x| ≤ c
  · rw [ite_eq_left hx, max_eq_left ((abs_le_iff_one_sub_sq_div_nonneg hc x).mp hx)]
  · rw [ite_eq_right hx, max_eq_right (not_le.mp ((abs_le_iff_one_sub_sq_div_nonneg hc x).not.mp
      hx)).le, zero_pow (by decide)]

/-- For `c > 0`, `tukeyLoss c` satisfies `IsMEstimatorLoss (tukeyLoss c) c (c ^ 2 / 6) 0`. -/
theorem isMEstimatorLoss_tukeyLoss {c : ℝ} (hc : 0 < c) :
    IsMEstimatorLoss (tukeyLoss c) c (c ^ 2 / 6) 0 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  refine ⟨hc, by positivity, le_rfl, by simp [hc.le], fun x hx ↦ ?_, ?_,
    fun x ↦ by simp [abs_neg], fun x hx0 y _ hxy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [tukeyLoss_apply]; split_ifs with hxc
    · have hpos : 0 < x ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hx) hc2
      have hle1 : x ^ 2 / c ^ 2 ≤ 1 := by
        rw [div_le_one hc2, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hxc
      exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith)
        (by decide)))
    · simp only [sub_zero, mul_one]; positivity
  · simp_rw [funext (tukeyLoss_eq_max hc)]; fun_prop
  · have hx' : 0 ≤ x := hx0
    rw [tukeyLoss_eq_max hc, tukeyLoss_eq_max hc]
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    have hm : max (1 - y ^ 2 / c ^ 2) 0 ≤ max (1 - x ^ 2 / c ^ 2) 0 :=
      max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hsq hc2.le) 1) le_rfl
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _) hm 3) 1) (by positivity)
  · rw [tukeyLoss_apply]; rcases eq_or_lt_of_le hx with heq | hlt
    · rw [ite_eq_left heq.symm.le, ← sq_abs x, ← heq, div_self hc2.ne', sub_self,
        zero_pow (by decide)]; ring
    · rw [ite_eq_right (not_le.mpr hlt)]; ring

private lemma hasDerivAt_piecewise_Icc {c : ℝ} (hc : 0 < c) {f p p' : ℝ → ℝ} {kL kR : ℝ}
    (hp : ∀ x, HasDerivAt p (p' x) x) (hpc_neg : p' (-c) = 0) (hpc_pos : p' c = 0)
    (hf_mid : ∀ x, |x| ≤ c → f x = p x)
    (hf_left : ∀ x, x ≤ -c → f x = kL) (hf_right : ∀ x, c ≤ x → f x = kR) (x : ℝ) :
    HasDerivAt f (if |x| ≤ c then p' x else 0) x := by
  have hjoin {a : ℝ} (hL : HasDerivWithinAt f 0 (Set.Iic a) a)
      (hR : HasDerivWithinAt f 0 (Set.Ici a) a) : HasDerivAt f 0 a := by
    have hu := hL.union hR; rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  rcases lt_trichotomy x (-c) with hltL | heqL | hgtL
  · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith)]
    exact (hasDerivAt_const x kL).congr_of_eventuallyEq <|
      (eventually_lt_nhds hltL).mono fun y hy ↦ hf_left y hy.le
  · rw [heqL, ite_eq_left (by rw [abs_neg, abs_of_pos hc]), hpc_neg]
    exact hjoin ((hasDerivAt_const (-c) kL).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy ↦ hf_left y hy) (hf_left (-c) le_rfl))
      ((hpc_neg ▸ (hp (-c)).hasDerivWithinAt).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds (by linarith : -c < c)).mono
          fun y hy hyge ↦ hf_mid y (abs_le.mpr ⟨hyge, hy.le⟩)))
        (hf_mid (-c) (by rw [abs_neg, abs_of_pos hc])))
  · rcases lt_trichotomy x c with hltR | heqR | hgtR
    · rw [ite_eq_left (abs_le.mpr ⟨hgtL.le, hltR.le⟩)]
      exact (hp x).congr_of_eventuallyEq <| ((eventually_gt_nhds hgtL).and
        (eventually_lt_nhds hltR)).mono fun y hy ↦ hf_mid y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    · rw [heqR, ite_eq_left (by rw [abs_of_pos hc]), hpc_pos]
      exact hjoin ((hpc_pos ▸ (hp c).hasDerivWithinAt).congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds (by linarith : -c < c)).mono
            fun y hy hyle ↦ hf_mid y (abs_le.mpr ⟨hy.le, hyle⟩)))
          (hf_mid c (by rw [abs_of_pos hc])))
        ((hasDerivAt_const c kR).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun y hy ↦ hf_right y hy) (hf_right c le_rfl))
    · rw [ite_eq_right (by rw [abs_of_pos (hc.trans hgtR)]; exact not_le.mpr hgtR)]
      exact (hasDerivAt_const x kR).congr_of_eventuallyEq <|
        (eventually_gt_nhds hgtR).mono fun y hy ↦ hf_right y hy.le

/-- Explicit derivative witness for `Papers.arxiv_2502_09145.tukeyLoss c` when `0 < c`. -/
theorem hasDerivAt_tukeyLoss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (tukeyLoss c) (if |x| ≤ c then x * (1 - x ^ 2 / c ^ 2) ^ 2 else 0) x := by
  let p : ℝ → ℝ := fun y ↦ (c ^ 2 / 6) * (1 - (1 - y ^ 2 / c ^ 2) ^ 3)
  let p' : ℝ → ℝ := fun y ↦ y * (1 - y ^ 2 / c ^ 2) ^ 2
  have hp (y : ℝ) : HasDerivAt p (p' y) y := by
    have h1 := ((hasDerivAt_pow 2 y).div_const (c ^ 2)).const_sub 1
    refine (((((hasDerivAt_pow 3 (1 - y ^ 2 / c ^ 2)).comp y h1).const_sub 1).const_mul
      (c ^ 2 / 6))).congr_deriv ?_
    dsimp only [p']; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [hc.ne']; ring
  have hloss := isMEstimatorLoss_tukeyLoss hc
  refine hasDerivAt_piecewise_Icc hc hp (kL := c ^ 2 / 6) (kR := c ^ 2 / 6)
    (by dsimp [p']; simp [hc.ne']) (by dsimp [p']; simp [hc.ne'])
    (fun y hy ↦ by rw [tukeyLoss_apply, ite_eq_left hy])
    (fun y hy ↦ by simpa using hloss.tail_eq (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun y hy ↦ by simpa using hloss.tail_eq (hy.trans (le_abs_self y))) x

/-- Explicit first derivative formula for `Papers.arxiv_2502_09145.tukeyLoss c` when `0 < c`. -/
theorem deriv_tukeyLoss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    deriv (tukeyLoss c) x = if |x| ≤ c then x * (1 - x ^ 2 / c ^ 2) ^ 2 else 0 :=
  (hasDerivAt_tukeyLoss hc x).deriv

/-- For `c > 0`, `tukeyLoss c` is globally `c`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tukeyLoss {c : ℝ} (hc : 0 < c) :
    LipschitzWith ⟨c, hc.le⟩ (tukeyLoss c) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tukeyLoss hc x).differentiableAt)
    fun x ↦ ?_
  change (‖deriv (tukeyLoss c) x‖₊ : ℝ) ≤ c
  rw [coe_nnNorm, Real.norm_eq_abs, deriv_tukeyLoss hc x]
  split_ifs with hx
  · have hsq : 0 ≤ 1 - x ^ 2 / c ^ 2 := (abs_le_iff_one_sub_sq_div_nonneg hc x).mp hx
    have hle1 : 1 - x ^ 2 / c ^ 2 ≤ 1 := sub_le_self _ (by positivity)
    have habs : |(1 - x ^ 2 / c ^ 2) ^ 2| = (1 - x ^ 2 / c ^ 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, habs]
    have hpow : (1 - x ^ 2 / c ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg x]
  · simpa using hc.le

/-- Explicit second-derivative witness for `Papers.arxiv_2502_09145.tukeyLoss c` when `0 < c`. -/
theorem hasDerivAt_deriv_tukeyLoss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (deriv (tukeyLoss c))
      (if |x| ≤ c then (1 - x ^ 2 / c ^ 2) * (1 - 5 * x ^ 2 / c ^ 2) else 0) x := by
  rw [funext (deriv_tukeyLoss hc)]
  let p : ℝ → ℝ := fun y ↦ y * (1 - y ^ 2 / c ^ 2) ^ 2
  let p' : ℝ → ℝ := fun y ↦ (1 - y ^ 2 / c ^ 2) * (1 - 5 * y ^ 2 / c ^ 2)
  have hp (y : ℝ) : HasDerivAt p (p' y) y := by
    have h1 := ((hasDerivAt_pow 2 y).div_const (c ^ 2)).const_sub 1
    refine ((hasDerivAt_id' y).mul ((hasDerivAt_pow 2 (1 - y ^ 2 / c ^ 2)).comp y h1)).congr_deriv
      ?_
    dsimp only [p']; simp only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one]; ring
  refine hasDerivAt_piecewise_Icc hc hp (kL := 0) (kR := 0)
    (by dsimp [p']; simp [hc.ne']) (by dsimp [p']; simp [hc.ne'])
    (fun y hy ↦ by rw [ite_eq_left hy])
    (fun y hy ↦ by
      rcases eq_or_lt_of_le hy with rfl | hlt
      · simp [hc.ne']
      · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith)])
    (fun y hy ↦ by
      rcases eq_or_lt_of_le hy with rfl | hlt
      · simp [hc.ne']
      · rw [ite_eq_right (by rw [abs_of_pos (hc.trans hlt)]; linarith)]) x

/-- Explicit second derivative formula for `Papers.arxiv_2502_09145.tukeyLoss c` when `0 < c`. -/
theorem deriv_deriv_tukeyLoss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    deriv (deriv (tukeyLoss c)) x =
      if |x| ≤ c then (1 - x ^ 2 / c ^ 2) * (1 - 5 * x ^ 2 / c ^ 2) else 0 :=
  (hasDerivAt_deriv_tukeyLoss hc x).deriv

/-- For `c > 0`, `tukeyLoss c` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_two_tukeyLoss {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (tukeyLoss c) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_tukeyLoss hc x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_tukeyLoss hc x).differentiableAt, ?_⟩
  have heq : deriv (deriv (tukeyLoss c)) =
      fun x : ℝ ↦ max (1 - x ^ 2 / c ^ 2) 0 * (1 - 5 * x ^ 2 / c ^ 2) := by
    ext x; rw [deriv_deriv_tukeyLoss hc]; by_cases hx : |x| ≤ c
    · rw [ite_eq_left hx, max_eq_left ((abs_le_iff_one_sub_sq_div_nonneg hc x).mp hx)]
    · rw [ite_eq_right hx, max_eq_right (not_le.mp ((abs_le_iff_one_sub_sq_div_nonneg hc x).not.mp
        hx)).le, zero_mul]
  rw [heq]; fun_prop

/-- For `c > 0`, `deriv (deriv (tukeyLoss c))` is `(8 / c)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_deriv_tukeyLoss {c : ℝ} (hc : 0 < c) :
    LipschitzWith ⟨8 / c, by positivity⟩ (deriv (deriv (tukeyLoss c))) := by
  let p : ℝ → ℝ := fun y ↦ (1 - y ^ 2 / c ^ 2) * (1 - 5 * y ^ 2 / c ^ 2)
  let p' : ℝ → ℝ := fun y ↦ (4 / c) * (5 * (y / c) ^ 3 - 3 * (y / c))
  have hp (y : ℝ) : HasDerivAt p (p' y) y := by
    have h1 := ((hasDerivAt_pow 2 y).div_const (c ^ 2)).const_sub 1
    have h2 := (((hasDerivAt_pow 2 y).const_mul 5).div_const (c ^ 2)).const_sub 1
    refine ((h1.mul h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [p']; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [hc.ne']; ring
  have hp_bound : ∀ y ∈ Set.Icc (-c) c, ‖deriv p y‖ ≤ 8 / c := fun y hy ↦ by
    rw [(hp y).deriv, Real.norm_eq_abs]; dsimp only [p']; set u : ℝ := y / c
    have hu_le : u ≤ 1 := (div_le_one hc).mpr hy.2
    have hu_ge : -1 ≤ u := (le_div_iff₀ hc).mpr (by linarith [hy.1])
    have hpoly1 : 5 * u ^ 3 - 3 * u ≤ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu_le) (by nlinarith : 0 ≤ 5 * u ^ 2 + 5 * u + 2)]
    have hpoly2 : -2 ≤ 5 * u ^ 3 - 3 * u := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + u) (by nlinarith : 0 ≤ 5 * u ^ 2 - 5 * u + 2)]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / c)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hpoly2, hpoly1⟩) (by positivity)).trans_eq
      (by ring)
  let cl : ℝ → ℝ := fun x ↦ max (-c) (min c x)
  have hcl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
    have h1 : cl x ≤ cl y := max_le_max_left (-c) (min_le_min_left c hxy)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    dsimp only [cl]; rw [max_def, max_def, min_def, min_def]; split_ifs <;> linarith
  have hg_eq (x : ℝ) : deriv (deriv (tukeyLoss c)) x = p (cl x) := by
    rw [deriv_deriv_tukeyLoss hc]; by_cases hx : |x| ≤ c
    · rw [ite_eq_left hx]; dsimp [cl, p]
      rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
    · rw [ite_eq_right hx]; have hgt : c < |x| := not_le.mp hx
      rcases le_or_gt 0 x with hx0 | hx0
      · have hcx : c < x := by rwa [abs_of_nonneg hx0] at hgt
        have hcl : cl x = c := by dsimp [cl]; rw [min_eq_left hcx.le, max_eq_right (by linarith)]
        rw [hcl]; dsimp [p]; simp [hc.ne']
      · have hxc : x < -c := by linarith [abs_of_neg hx0 ▸ hgt]
        have hcl : cl x = -c := max_eq_left (le_trans (min_le_right _ _) hxc.le)
        rw [hcl]; dsimp [p]; simp [hc.ne']
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; simp only [Real.dist_eq]; rw [hg_eq x, hg_eq y]
  have hcl_mem (z : ℝ) : cl z ∈ Set.Icc (-c) c :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmvt := (convex_Icc (-c) c).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hp z).differentiableAt) hp_bound (hcl_mem y) (hcl_mem x)
  simp only [Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (hcl_lip x y) (by positivity))

end ConcreteLosses

/-! ### Sample M-estimator loss -/

section SampleLoss

/-- Sample M-estimation objective function `R_n(μ) = ∑ i : Fin n, ρ ((y i - μ) / σHat)`. -/
def sampleLoss (ρ : ℝ → ℝ) {n : ℕ} (y : Fin n → ℝ) (σHat μ : ℝ) : ℝ :=
  ∑ i : Fin n, ρ ((y i - μ) / σHat)
/-- Unfolding identity for `Papers.arxiv_2502_09145.sampleLoss`. -/
theorem sampleLoss_def (ρ : ℝ → ℝ) {n : ℕ} (y : Fin n → ℝ) (σHat : ℝ) :
    sampleLoss ρ y σHat = fun μ ↦ ∑ i : Fin n, ρ ((y i - μ) / σHat) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.sampleLoss`. -/
@[simp, grind =] theorem sampleLoss_apply (ρ : ℝ → ℝ) {n : ℕ} (y : Fin n → ℝ) (σHat μ : ℝ) :
    sampleLoss ρ y σHat μ = ∑ i : Fin n, ρ ((y i - μ) / σHat) := rfl

/-- Continuity of `Papers.arxiv_2502_09145.sampleLoss ρ y σHat` in `μ` whenever `ρ` is continuous.
Continuity of `Papers.arxiv_2502_09145.sampleLoss ρ y σHat` in `μ` whenever `ρ` is continuous. -/
theorem continuous_sampleLoss {ρ : ℝ → ℝ} (hρ : Continuous ρ) {n : ℕ} (y : Fin n → ℝ)
    (σHat : ℝ) : Continuous (sampleLoss ρ y σHat) := by
  rw [sampleLoss_def]
  exact continuous_finsetSum Finset.univ fun _ _ ↦
    hρ.comp (((continuous_const.sub continuous_id).div_const σHat))

/-- Location-scale invariance of `Papers.arxiv_2502_09145.sampleLoss` under `y i = μ₀ + σ₀ * ε i`.
Location-scale invariance of `Papers.arxiv_2502_09145.sampleLoss` under `y i = μ₀ + σ₀ * ε i`. -/
theorem sampleLoss_affine (ρ : ℝ → ℝ) {n : ℕ} (ε : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (σHat μ : ℝ) :
    sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε i) (σ₀ * σHat) (μ₀ + σ₀ * μ) = sampleLoss ρ ε σHat μ := by
  simp only [sampleLoss_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  rw [show μ₀ + σ₀ * ε i - (μ₀ + σ₀ * μ) = σ₀ * (ε i - μ) by ring, mul_div_mul_left _ _ hσ₀]

/-- Location-scale reduction of `Papers.arxiv_2502_09145.sampleLoss` to normalized `(σHat / σ₀,
(μ - μ₀) / σ₀)`. -/
theorem sampleLoss_location_scale (ρ : ℝ → ℝ) {n : ℕ} (ε : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (σHat μ : ℝ) :
    sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε i) σHat μ =
      sampleLoss ρ ε (σHat / σ₀) ((μ - μ₀) / σ₀) := by
  have h := sampleLoss_affine ρ ε μ₀ hσ₀ (σHat / σ₀) ((μ - μ₀) / σ₀)
  rwa [mul_div_cancel₀ _ hσ₀, mul_div_cancel₀ _ hσ₀, add_sub_cancel] at h

/-- Nonnegativity of `Papers.arxiv_2502_09145.sampleLoss` when `ρ` is everywhere nonnegative. -/
theorem sampleLoss_nonneg {ρ : ℝ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {n : ℕ} (y : Fin n → ℝ)
    (σHat μ : ℝ) : 0 ≤ sampleLoss ρ y σHat μ := Finset.sum_nonneg fun _ _ ↦ hρ _

end SampleLoss

/-! ### Empirical quantiles, IQR, MAD, and scale consistency factors -/

section ScaleEstimators

/-- Empirical `p`-quantile of a finite sample `y : Fin n → ℝ`, guarded at `n = 0` by `0`. -/
def sampleQuantile {n : ℕ} (y : Fin n → ℝ) (p : ℝ) : ℝ :=
  if h : 0 < n then let _ : NeZero n := ⟨h.ne'⟩
    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).quantile p else 0
/-- Unfolding identity for `Papers.arxiv_2502_09145.sampleQuantile`. -/
theorem sampleQuantile_def {n : ℕ} (y : Fin n → ℝ) :
    sampleQuantile y = fun p ↦ if h : 0 < n then let _ : NeZero n := ⟨h.ne'⟩
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).quantile p else 0 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.sampleQuantile`. -/
@[simp, grind =] theorem sampleQuantile_apply {n : ℕ} (y : Fin n → ℝ) (p : ℝ) :
    sampleQuantile y p = if h : 0 < n then let _ : NeZero n := ⟨h.ne'⟩
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).quantile p else 0 := rfl

/-- Empirical `p`-quantile restricted to `s : Finset (Fin n)`, guarded on empty `s` by `0`. -/
def subsetQuantile {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) (p : ℝ) : ℝ :=
  if h : s.Nonempty then let _ : Nonempty s := Finset.Nonempty.coe_sort h
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : s ↦ y i.1) : Measure ℝ).quantile p
  else 0
/-- Unfolding identity for `Papers.arxiv_2502_09145.subsetQuantile`. -/
theorem subsetQuantile_def {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ) :
    subsetQuantile s y = fun p ↦ if h : s.Nonempty then
      let _ : Nonempty s := Finset.Nonempty.coe_sort h
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : s ↦ y i.1) : Measure ℝ).quantile p
    else 0 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.subsetQuantile`. -/
@[simp, grind =] theorem subsetQuantile_apply {n : ℕ} (s : Finset (Fin n)) (y : Fin n → ℝ)
    (p : ℝ) : subsetQuantile s y p = if h : s.Nonempty then
      let _ : Nonempty s := Finset.Nonempty.coe_sort h
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : s ↦ y i.1) : Measure ℝ).quantile p
    else 0 := rfl

/-- Restricting `subsetQuantile` to `Finset.univ` recovers `sampleQuantile`. -/
theorem subsetQuantile_univ {n : ℕ} (y : Fin n → ℝ) (p : ℝ) :
    subsetQuantile Finset.univ y p = sampleQuantile y p := by
  rw [subsetQuantile_apply, sampleQuantile_apply]
  by_cases h : 0 < n
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩
    have : NeZero n := ⟨h.ne'⟩
    have : Nonempty (Finset.univ : Finset (Fin n)) := Finset.Nonempty.coe_sort hne
    rw [dite_eq_left hne, dite_eq_left h]; dsimp only
    let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
      ⟨fun i ↦ i.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    change (TauCeti.Probability.empiricalMeasureOfFintype (y ∘ e) : Measure ℝ).quantile p = _
    rw [congrArg (↑· : ProbabilityMeasure ℝ → Measure ℝ)
      (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e y)]
  · have hemp : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨⟨i, hi⟩, _⟩ ↦ h (by omega)
    rw [dite_eq_right hemp, dite_eq_right h]

private lemma empiricalQuantile_le_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (y : κ → ℝ) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ).quantile p ≤ x ↔
      p * (Fintype.card κ : ℝ) ≤ ((Finset.univ.filter fun i ↦ y i ≤ x).card : ℝ) := by
  rw [Measure.quantile_le_iff _ hp0 hp1]
  have hcdf : cdf (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) x =
      ((Finset.univ.filter fun i ↦ y i ≤ x).card : ℝ) / (Fintype.card κ : ℝ) := by
    change empiricalCdfOfFintype y x = _
    rw [empiricalCdfOfFintype_apply, inv_mul_eq_div]; congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : y i ≤ x <;> simp [hi]
  rw [hcdf, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]

/-- Counting characterization of `Papers.arxiv_2502_09145.sampleQuantile` for `0 < n, p ∈ (0, 1)`.
Counting characterization of `Papers.arxiv_2502_09145.sampleQuantile` for `0 < n, p ∈ (0, 1)`. -/
theorem sampleQuantile_le_iff {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) {p x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    sampleQuantile y p ≤ x ↔
      p * (n : ℝ) ≤ ((Finset.univ.filter fun i ↦ y i ≤ x).card : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [sampleQuantile_apply, dite_eq_left hn]; dsimp only
  simpa using empiricalQuantile_le_iff y hp0 hp1

/-- Counting characterization of `Papers.arxiv_2502_09145.subsetQuantile` for nonempty `s`, `p ∈
(0, 1)`.
-/
theorem subsetQuantile_le_iff {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) (y : Fin n → ℝ)
    {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    subsetQuantile s y p ≤ x ↔ p * (s.card : ℝ) ≤ ((s.filter fun i ↦ y i ≤ x).card : ℝ) := by
  have : Nonempty s := Finset.Nonempty.coe_sort hs
  rw [subsetQuantile_apply, dite_eq_left hs]; dsimp only
  have hiff := empiricalQuantile_le_iff (fun i : s ↦ y i.1) (x := x) hp0 hp1
  rw [Fintype.card_coe] at hiff; refine hiff.trans ?_
  have hcard : (Finset.univ.filter fun i : s ↦ y i.1 ≤ x).card = (s.filter fun i ↦ y i ≤ x).card :=
    Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨i.2, hi⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦ by
      simp only [Finset.mem_filter] at hi; exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
  rw [hcard]

/-- Positive affine equivariance of `Papers.arxiv_2502_09145.sampleQuantile` for `0 < n, p ∈ (0,
1)`. -/
theorem sampleQuantile_affine {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    sampleQuantile (fun i ↦ μ₀ + σ₀ * ε i) p = μ₀ + σ₀ * sampleQuantile ε p := by
  refine eq_of_forall_ge_iff fun x ↦ ?_; rw [sampleQuantile_le_iff hn _ hp0 hp1]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ μ₀ + σ₀ * ε i ≤ x) =
      Finset.univ.filter fun i : Fin n ↦ ε i ≤ (x - μ₀) / σ₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [le_div_iff₀ hσ₀]; constructor <;> intro h <;> linarith
  rw [hfilt, ← sampleQuantile_le_iff hn ε hp0 hp1, le_div_iff₀ hσ₀]
  constructor <;> intro h <;> linarith

/-- Coordinatewise monotonicity of `Papers.arxiv_2502_09145.sampleQuantile` for `p ∈ (0, 1)`. -/
theorem sampleQuantile_mono {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : sampleQuantile x p ≤ sampleQuantile y p := by
  by_cases hn : 0 < n
  · refine (sampleQuantile_le_iff hn x hp0 hp1).mpr (((sampleQuantile_le_iff hn y hp0 hp1).mp
      le_rfl).trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (h i).trans hi
  · simp [sampleQuantile_apply, hn]

/-- Interquartile-range scale estimator `sampleIQR k y = k * (q̂_{3/4} - q̂_{1/4})`. -/
def sampleIQR (k : ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  k * (sampleQuantile y (3 / 4) - sampleQuantile y (1 / 4))
/-- Unfolding identity for `Papers.arxiv_2502_09145.sampleIQR`. -/
theorem sampleIQR_def (k : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    sampleIQR k y = k * (sampleQuantile y (3 / 4) - sampleQuantile y (1 / 4)) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.sampleIQR`. -/
@[simp, grind =] theorem sampleIQR_apply (k : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    sampleIQR k y = k * (sampleQuantile y (3 / 4) - sampleQuantile y (1 / 4)) := rfl

/-- Location invariance and positive scale equivariance of `Papers.arxiv_2502_09145.sampleIQR`. -/
theorem sampleIQR_affine (k : ℝ) {n : ℕ} (ε : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    sampleIQR k (fun i ↦ μ₀ + σ₀ * ε i) = σ₀ * sampleIQR k ε := by
  by_cases hn : 0 < n
  · simp only [sampleIQR_apply]
    rw [sampleQuantile_affine hn ε μ₀ hσ₀ (by norm_num) (by norm_num),
      sampleQuantile_affine hn ε μ₀ hσ₀ (by norm_num) (by norm_num)]; ring
  · simp [sampleIQR_apply, sampleQuantile_apply, hn]

/-- Median absolute deviation scale estimator `sampleMAD k y = k * q̂_{1/2}(|y_i - q̂_{1/2}(y)|)`.
-/
def sampleMAD (k : ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  k * sampleQuantile (fun i ↦ |y i - sampleQuantile y (1 / 2)|) (1 / 2)
/-- Unfolding identity for `Papers.arxiv_2502_09145.sampleMAD`. -/
theorem sampleMAD_def (k : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    sampleMAD k y = k * sampleQuantile (fun i ↦ |y i - sampleQuantile y (1 / 2)|) (1 / 2) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.sampleMAD`. -/
@[simp, grind =] theorem sampleMAD_apply (k : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    sampleMAD k y = k * sampleQuantile (fun i ↦ |y i - sampleQuantile y 2⁻¹|) 2⁻¹ := by
  rw [sampleMAD_def, one_div]

/-- Location invariance and positive scale equivariance of `Papers.arxiv_2502_09145.sampleMAD`. -/
theorem sampleMAD_affine (k : ℝ) {n : ℕ} (ε : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    sampleMAD k (fun i ↦ μ₀ + σ₀ * ε i) = σ₀ * sampleMAD k ε := by
  by_cases hn : 0 < n
  · simp only [sampleMAD_def]
    rw [sampleQuantile_affine hn ε μ₀ hσ₀ (by norm_num) (by norm_num)]
    have habs : (fun i : Fin n ↦ |μ₀ + σ₀ * ε i - (μ₀ + σ₀ * sampleQuantile ε (1 / 2))|) =
        fun i : Fin n ↦ 0 + σ₀ * |ε i - sampleQuantile ε (1 / 2)| := by
      ext i; rw [show μ₀ + σ₀ * ε i - (μ₀ + σ₀ * sampleQuantile ε (1 / 2)) =
        σ₀ * (ε i - sampleQuantile ε (1 / 2)) by ring, abs_mul, abs_of_pos hσ₀, zero_add]
    rw [habs, sampleQuantile_affine hn _ 0 hσ₀ (by norm_num) (by norm_num), zero_add]; ring
  · simp [sampleQuantile_apply, hn]

/-- Gaussian consistency normalizing constant `(q^Φ_{3/4} - q^Φ_{1/4})⁻¹` for the IQR. -/
def normIQRConst : ℝ := (stdNormalQuantile (3 / 4) - stdNormalQuantile (1 / 4))⁻¹
/-- Unfolding identity for `Papers.arxiv_2502_09145.normIQRConst`. -/
theorem normIQRConst_def :
    normIQRConst = (stdNormalQuantile (3 / 4) - stdNormalQuantile (1 / 4))⁻¹ := rfl
/-- Positivity of `Papers.arxiv_2502_09145.normIQRConst`. -/
theorem normIQRConst_pos : 0 < normIQRConst := by
  rw [normIQRConst_def, inv_pos, sub_pos]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

/-- Gaussian consistency normalizing constant `(q^Φ_{3/4})⁻¹` for the MAD. -/
def normMADConst : ℝ := (stdNormalQuantile (3 / 4))⁻¹
/-- Unfolding identity for `Papers.arxiv_2502_09145.normMADConst`. -/
theorem normMADConst_def : normMADConst = (stdNormalQuantile (3 / 4))⁻¹ := rfl
/-- Positivity of `Papers.arxiv_2502_09145.normMADConst`. -/
theorem normMADConst_pos : 0 < normMADConst := by
  rw [normMADConst_def, inv_pos, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

/-- Asymptotic IQR scale consistency factor `\varsigma_IQR`.
-/
def consistencyFactorIQR (F : ℝ → ℝ) (lam ϱ : ℝ) : ℝ :=
  normIQRConst * (genInvCdf F ((3 / 4 - ϱ) / lam) - genInvCdf F ((1 / 4 - ϱ) / lam))
/-- Unfolding identity for `Papers.arxiv_2502_09145.consistencyFactorIQR`. -/
theorem consistencyFactorIQR_def (F : ℝ → ℝ) (lam ϱ : ℝ) :
    consistencyFactorIQR F lam ϱ =
      normIQRConst * (genInvCdf F ((3 / 4 - ϱ) / lam) - genInvCdf F ((1 / 4 - ϱ) / lam)) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.consistencyFactorIQR`. -/
@[simp, grind =] theorem consistencyFactorIQR_apply (F : ℝ → ℝ) (lam ϱ : ℝ) :
    consistencyFactorIQR F lam ϱ =
      normIQRConst * (genInvCdf F ((3 / 4 - ϱ) / lam) - genInvCdf F ((1 / 4 - ϱ) / lam)) := rfl

/-- Under uncontaminated standard normal errors (`λ = 1, ϱ = 0`), `consistencyFactorIQR = 1`. -/
theorem consistencyFactorIQR_gaussianReal_one_zero :
    consistencyFactorIQR (cdf (gaussianReal 0 1)) 1 0 = 1 := by
  rw [consistencyFactorIQR_apply, sub_zero, sub_zero, div_one, div_one, ← stdNormalQuantile_def,
    ← stdNormalQuantile_def, normIQRConst_def]
  exact inv_mul_cancel₀ (sub_pos.mpr (strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num))).ne'

/-- Asymptotic MAD scale consistency factor `\varsigma_MAD`.
-/
def consistencyFactorMAD (F : ℝ → ℝ) (lam ϱ : ℝ) : ℝ :=
  normMADConst * sInf {d : ℝ | 0 ≤ d ∧ 1 / (2 * lam) ≤
    F (genInvCdf F ((1 / 2 - ϱ) / lam) + d) - F (genInvCdf F ((1 / 2 - ϱ) / lam) - d)}
/-- Unfolding identity for `Papers.arxiv_2502_09145.consistencyFactorMAD`. -/
theorem consistencyFactorMAD_def (F : ℝ → ℝ) (lam ϱ : ℝ) :
    consistencyFactorMAD F lam ϱ = normMADConst * sInf {d : ℝ | 0 ≤ d ∧ 1 / (2 * lam) ≤
      F (genInvCdf F ((1 / 2 - ϱ) / lam) + d) - F (genInvCdf F ((1 / 2 - ϱ) / lam) - d)} := rfl
/-- Pointwise evaluation of `Papers.arxiv_2502_09145.consistencyFactorMAD`. -/
@[simp, grind =] theorem consistencyFactorMAD_apply (F : ℝ → ℝ) (lam ϱ : ℝ) :
    consistencyFactorMAD F lam ϱ = normMADConst * sInf {d : ℝ | 0 ≤ d ∧ (2 * lam)⁻¹ ≤
      F (genInvCdf F ((2⁻¹ - ϱ) / lam) + d) - F (genInvCdf F ((2⁻¹ - ϱ) / lam) - d)} := by
  rw [consistencyFactorMAD_def, one_div, one_div]

/-- Under uncontaminated standard normal errors (`λ = 1, ϱ = 0`), `consistencyFactorMAD = 1`. -/
theorem consistencyFactorMAD_gaussianReal_one_zero :
    consistencyFactorMAD (cdf (gaussianReal 0 1)) 1 0 = 1 := by
  rw [consistencyFactorMAD_def, sub_zero, div_one, ← stdNormalQuantile_def,
    stdNormalQuantile_one_half]
  have hset : {d : ℝ | 0 ≤ d ∧ 1 / (2 * (1 : ℝ)) ≤
      cdf (gaussianReal 0 1) (0 + d) - cdf (gaussianReal 0 1) (0 - d)} =
      Set.Ici (stdNormalQuantile (3 / 4)) := by
    ext d; simp only [mem_ofPred_eq, mem_Ici, zero_add, zero_sub,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, mul_one]
    have hqpos : 0 ≤ stdNormalQuantile (3 / 4) := by
      rw [← stdNormalQuantile_one_half]; exact (strictMonoOn_stdNormalQuantile
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)).le
    have hiff : stdNormalQuantile (3 / 4) ≤ d ↔ 3 / 4 ≤ cdf (gaussianReal 0 1) d := by
      rw [stdNormalQuantile_def]
      exact (isCdf_cdf (gaussianReal 0 1)).genInvCdf_le_iff (by norm_num) (by norm_num)
    exact ⟨fun ⟨_, hd⟩ ↦ hiff.mpr (by linarith),
      fun hd ↦ ⟨hqpos.trans hd, by linarith [hiff.mp hd]⟩⟩
  rw [hset, csInf_Ici, normMADConst_def]
  exact inv_mul_cancel₀ (by
    rw [← stdNormalQuantile_one_half]; exact (strictMonoOn_stdNormalQuantile
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)).ne')

end ScaleEstimators


end Papers.arxiv_2502_09145

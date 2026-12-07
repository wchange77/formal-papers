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

public import Papers.arxiv_2502_09145.Defs

/-!
# Contamination Index Sequences and Model Assumptions

Asymptotic contamination index sequences and model assumption predicates for M-estimation under
a fixed asymptotic proportion of contaminated observations (`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.IsContaminationIndexSeq` (`Section 3.1`)
- `Papers.arxiv_2502_09145.IsAssumpBoundedness` (`Assumption 3.1`)
- `Papers.arxiv_2502_09145.IsAssumpConsistency` (`Assumption 3.2`)
- `Papers.arxiv_2502_09145.IsWellSeparatedSampleLoss` (repaired `Assumption 3.2`(iii))
- `Papers.arxiv_2502_09145.IsAssumpDistribution` (`Assumption 3.3`)
- `Papers.arxiv_2502_09145.IsAssumpNonConsistency` (`Assumption 3.4`)
- `Papers.arxiv_2502_09145.IsAssumpIQRBounded` (`Assumption 3.5`)
- `Papers.arxiv_2502_09145.IsAssumpScaleInconsistency` (`Assumption 3.6`)
- `Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp` (repaired `Assumption 3.6`)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Contamination index sequence and model assumptions -/

section ContaminationModel

/-- Sequence of uncontaminated index sets `ζ n ⊆ Fin n` with proportion `|ζ n| / n → lam`. -/
def IsContaminationIndexSeq (ζ : (n : ℕ) → Finset (Fin n)) (lam : ℝ) : Prop :=
  1 / 2 < lam ∧ lam ≤ 1 ∧ Tendsto (fun n ↦ ((ζ n).card : ℝ) / (n : ℝ)) atTop (𝓝 lam)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsContaminationIndexSeq`. -/
theorem isContaminationIndexSeq_def (ζ : (n : ℕ) → Finset (Fin n)) (lam : ℝ) :
    IsContaminationIndexSeq ζ lam =
      (1 / 2 < lam ∧ lam ≤ 1 ∧ Tendsto (fun n ↦ ((ζ n).card : ℝ) / (n : ℝ)) atTop (𝓝 lam)) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsContaminationIndexSeq`. -/
@[simp, grind =] theorem isContaminationIndexSeq_iff {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ} :
    IsContaminationIndexSeq ζ lam ↔
      2⁻¹ < lam ∧ lam ≤ 1 ∧ Tendsto (fun n ↦ ((ζ n).card : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
  rw [isContaminationIndexSeq_def, one_div]

namespace IsContaminationIndexSeq

variable {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}

/-- Lower bound `1 / 2 < lam`. -/
theorem lam_gt_half (h : IsContaminationIndexSeq ζ lam) : 1 / 2 < lam := h.1
/-- Strict positivity of `lam`. -/
theorem lam_pos (h : IsContaminationIndexSeq ζ lam) : 0 < lam := by linarith [h.1]
/-- Upper bound `lam ≤ 1`. -/
theorem lam_le_one (h : IsContaminationIndexSeq ζ lam) : lam ≤ 1 := h.2.1
/-- Convergence `|ζ n| / n → lam`. -/
theorem tendsto_ratio (h : IsContaminationIndexSeq ζ lam) :
    Tendsto (fun n ↦ ((ζ n).card : ℝ) / (n : ℝ)) atTop (𝓝 lam) := h.2.2

/-- The cardinality `(ζ n).card` tends to `+∞` as `n → ∞`. -/
theorem tendsto_card (h : IsContaminationIndexSeq ζ lam) :
    Tendsto (fun n ↦ (ζ n).card) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.tendsto_ratio.eventually (lt_mem_nhds h.lam_gt_half))
  refine ⟨max N (2 * b + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcard : (n : ℝ) / 2 < ((ζ n).card : ℝ) := by
    have := (lt_div_iff₀ hn_pos).mp (hN n ((le_max_left _ _).trans hn)); linarith
  have hb_real : (b : ℝ) < ((ζ n).card : ℝ) := by
    have : (2 * b + 1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N (2 * b + 1)).trans hn
    linarith
  exact_mod_cast hb_real.le

/-- The real-valued cardinality `((ζ n).card : ℝ)` tends to `+∞` as `n → ∞`. -/
theorem tendsto_card_real (h : IsContaminationIndexSeq ζ lam) :
    Tendsto (fun n ↦ ((ζ n).card : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.tendsto_card

/-- Eventually all uncontaminated index sets `ζ n` are nonempty. -/
theorem eventually_nonempty (h : IsContaminationIndexSeq ζ lam) :
    ∀ᶠ n in atTop, (ζ n).Nonempty :=
  (h.tendsto_card.eventually (eventually_ge_atTop 1)).mono fun _ hn ↦ Finset.card_pos.mp hn

/-- The inverse proportion `(n : ℝ) / ((ζ n).card : ℝ)` converges to `lam⁻¹`. -/
theorem tendsto_inv_ratio (h : IsContaminationIndexSeq ζ lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((ζ n).card : ℝ)) atTop (𝓝 lam⁻¹) :=
  (h.tendsto_ratio.inv₀ h.lam_pos.ne').congr fun n ↦ inv_div ((ζ n).card : ℝ) (n : ℝ)

end IsContaminationIndexSeq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Assumption 3.1: scale convergence `σHat → ς * σ₀`,
`O_p(1)` good-sample second moments, and local uniform convergence of good-sample losses. -/
def IsAssumpBoundedness (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (σHat : (n : ℕ) → Ω n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ)
    (σ₀ ς : ℝ) (rhoTilde : ℝ → ℝ) : Prop :=
  0 < ς ∧ TendstoInProb P σHat (ς * σ₀) ∧
  BoundedInProb P (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2) ∧
  ∃ δ > 0, ContinuousOn rhoTilde (Metric.ball ς δ) ∧ ∀ η > 0, Tendsto (fun n ↦ P n
    {ω | ∃ α ∈ Metric.ball ς δ,
      η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α|}) atTop (𝓝 0)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpBoundedness`. -/
theorem isAssumpBoundedness_def (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (σHat : (n : ℕ) → Ω n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (σ₀ ς : ℝ)
    (rhoTilde : ℝ → ℝ) : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde = (0 < ς ∧
      TendstoInProb P σHat (ς * σ₀) ∧
      BoundedInProb P (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2) ∧
      ∃ δ > 0, ContinuousOn rhoTilde (Metric.ball ς δ) ∧ ∀ η > 0, Tendsto (fun n ↦ P n
        {ω | ∃ α ∈ Metric.ball ς δ,
          η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α|}) atTop (𝓝 0)) :=
  rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpBoundedness`. -/
@[simp, grind =] theorem isAssumpBoundedness_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)}
    {ρ : ℝ → ℝ} {σ₀ ς : ℝ} {rhoTilde : ℝ → ℝ} :
    IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde ↔ 0 < ς ∧ TendstoInProb P σHat (ς * σ₀) ∧
      BoundedInProb P (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2) ∧
      ∃ δ > 0, ContinuousOn rhoTilde (Metric.ball ς δ) ∧ ∀ η > 0, Tendsto (fun n ↦ P n
        {ω | ∃ α ∈ Metric.ball ς δ,
          η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α|}) atTop (𝓝 0) :=
  Iff.rfl

/-- Verbatim Assumption 3.2: diverging squared outlier errors,
global Lipschitz `ρ`, and closeness of oracle good-sample minimizers to `μ₀`. -/
def IsAssumpConsistency (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (μ₀ σ₀ ς : ℝ) : Prop :=
  (∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, (ε n ω j) ^ 2 ≤ M}) atTop (𝓝 0)) ∧
  (∃ C > 0, ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ C * |x₁ - x₂|) ∧
  ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ,
    IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧
      δ ≤ |μ - μ₀|}) atTop (𝓝 0)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpConsistency`. -/
theorem isAssumpConsistency_def (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (μ₀ σ₀ ς : ℝ) :
    IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς =
      ((∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, (ε n ω j) ^ 2 ≤ M}) atTop (𝓝 0)) ∧
      (∃ C > 0, ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ C * |x₁ - x₂|) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ,
        IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧
          δ ≤ |μ - μ₀|}) atTop (𝓝 0)) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpConsistency`. -/
@[simp, grind =] theorem isAssumpConsistency_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {μ₀ σ₀ ς : ℝ} : IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς ↔
      (∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, (ε n ω j) ^ 2 ≤ M}) atTop (𝓝 0)) ∧
      (∃ C > 0, ∀ x₁ x₂ : ℝ, |ρ x₁ - ρ x₂| ≤ C * |x₁ - x₂|) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ,
        IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧
          δ ≤ |μ - μ₀|}) atTop (𝓝 0) := Iff.rfl

/-- Repaired Assumption 3.2(iii): asymptotic well-separation of the normalized oracle sample loss
`h⁻¹ ∑_{i ∈ ζ n} ρ((y_i - μ)/(σ₀ ς))` away from `μ₀` on compact balls `[μ₀ - B, μ₀ + B]`. -/
def IsWellSeparatedSampleLoss (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (μ₀ σ₀ ς : ℝ) : Prop :=
  ∀ δ > 0, ∀ B > 0, ∃ η > 0, Tendsto (fun n ↦ P n {ω | ¬ ∃ ν : ℝ, |ν - μ₀| < δ ∧
    ∀ μ : ℝ, δ ≤ |μ - μ₀| → |μ - μ₀| ≤ B → ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n,
      ρ ((μ₀ + σ₀ * ε n ω i - ν) / (σ₀ * ς)) + η ≤
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς))}) atTop (𝓝 0)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsWellSeparatedSampleLoss`. -/
theorem isWellSeparatedSampleLoss_def (P : (n : ℕ) → Measure (Ω n))
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ)
    (μ₀ σ₀ ς : ℝ) : IsWellSeparatedSampleLoss P ε ζ ρ μ₀ σ₀ ς =
      (∀ δ > 0, ∀ B > 0, ∃ η > 0, Tendsto (fun n ↦ P n {ω | ¬ ∃ ν : ℝ, |ν - μ₀| < δ ∧
        ∀ μ : ℝ, δ ≤ |μ - μ₀| → |μ - μ₀| ≤ B → ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n,
          ρ ((μ₀ + σ₀ * ε n ω i - ν) / (σ₀ * ς)) + η ≤
            ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς))})
        atTop (𝓝 0)) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsWellSeparatedSampleLoss`. -/
@[simp, grind =] theorem isWellSeparatedSampleLoss_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {μ₀ σ₀ ς : ℝ} : IsWellSeparatedSampleLoss P ε ζ ρ μ₀ σ₀ ς ↔
      ∀ δ > 0, ∀ B > 0, ∃ η > 0, Tendsto (fun n ↦ P n {ω | ¬ ∃ ν : ℝ, |ν - μ₀| < δ ∧
        ∀ μ : ℝ, δ ≤ |μ - μ₀| → |μ - μ₀| ≤ B → ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n,
          ρ ((μ₀ + σ₀ * ε n ω i - ν) / (σ₀ * ς)) + η ≤
            ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μ) / (σ₀ * ς))})
        atTop (𝓝 0) := Iff.rfl

/-- Assumption 3.3: `√n`-rate for `σHat / σ₀`, i.i.d. good
errors with curvature/second-moment bounds, Lipschitz `ρ''`, and oracle asymptotic normality. -/
def IsAssumpDistribution (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (σHat : (n : ℕ) → Ω n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (μ₀ σ₀ ς Vς : ℝ) : Prop :=
  0 < Vς ∧ BoundedInProb P (fun n ω ↦ √(n : ℝ) * (σHat n ω / σ₀ - ς)) ∧
  (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1)
    (P n)) ∧ (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
    Integrable (fun x ↦ deriv (deriv ρ) (x / ς)) Q ∧ 0 < ∫ x, deriv (deriv ρ) (x / ς) ∂Q ∧
    MemLp (fun x ↦ x * deriv (deriv ρ) (x / ς)) 2 Q ∧
    ∫ x, x * deriv (deriv ρ) (x / ς) ∂Q = 0) ∧
  (ContDiff ℝ 2 ρ ∧ ∃ L : ℝ≥0, LipschitzWith L (deriv (deriv ρ))) ∧
  ∃ μHatZeta : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (μHatZeta n)) ∧
    (∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς)))
      Set.univ (μHatZeta n ω)) ∧
    TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))) ∧
    ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ, IsMinOn (fun m ↦ ∑ i ∈ ζ n,
      ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧ δ ≤ √(n : ℝ) * |μ - μHatZeta n ω|})
      atTop (𝓝 0)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpDistribution`. -/
theorem isAssumpDistribution_def (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (σHat : (n : ℕ) → Ω n → ℝ) (ζ : (n : ℕ) → Finset (Fin n))
    (ρ : ℝ → ℝ) (μ₀ σ₀ ς Vς : ℝ) : IsAssumpDistribution P ε σHat ζ ρ μ₀ σ₀ ς Vς = (0 < Vς ∧
      BoundedInProb P (fun n ω ↦ √(n : ℝ) * (σHat n ω / σ₀ - ς)) ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1)
        (P n)) ∧ (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
        Integrable (fun x ↦ deriv (deriv ρ) (x / ς)) Q ∧ 0 < ∫ x, deriv (deriv ρ) (x / ς) ∂Q ∧
        MemLp (fun x ↦ x * deriv (deriv ρ) (x / ς)) 2 Q ∧
        ∫ x, x * deriv (deriv ρ) (x / ς) ∂Q = 0) ∧
      (ContDiff ℝ 2 ρ ∧ ∃ L : ℝ≥0, LipschitzWith L (deriv (deriv ρ))) ∧
      ∃ μHatZeta : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (μHatZeta n)) ∧
        (∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς)))
          Set.univ (μHatZeta n ω)) ∧
        TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) atTop
          (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))) ∧
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ, IsMinOn (fun m ↦ ∑ i ∈ ζ n,
          ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧
            δ ≤ √(n : ℝ) * |μ - μHatZeta n ω|}) atTop (𝓝 0)) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpDistribution`. -/
@[simp, grind =] theorem isAssumpDistribution_iff {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ε : (n : ℕ) → Ω n → Fin n → ℝ}
    {σHat : (n : ℕ) → Ω n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {μ₀ σ₀ ς Vς : ℝ} :
    IsAssumpDistribution P ε σHat ζ ρ μ₀ σ₀ ς Vς ↔ 0 < Vς ∧
      BoundedInProb P (fun n ω ↦ √(n : ℝ) * (σHat n ω / σ₀ - ς)) ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1)
        (P n)) ∧ (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
        Integrable (fun x ↦ deriv (deriv ρ) (x / ς)) Q ∧ 0 < ∫ x, deriv (deriv ρ) (x / ς) ∂Q ∧
        MemLp (fun x ↦ x * deriv (deriv ρ) (x / ς)) 2 Q ∧
        ∫ x, x * deriv (deriv ρ) (x / ς) ∂Q = 0) ∧
      (ContDiff ℝ 2 ρ ∧ ∃ L : ℝ≥0, LipschitzWith L (deriv (deriv ρ))) ∧
      ∃ μHatZeta : (n : ℕ) → Ω n → ℝ, (∀ n, Measurable (μHatZeta n)) ∧
        (∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς)))
          Set.univ (μHatZeta n ω)) ∧
        TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) atTop
          (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))) ∧
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ μ : ℝ, IsMinOn (fun m ↦ ∑ i ∈ ζ n,
          ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))) Set.univ μ ∧
            δ ≤ √(n : ℝ) * |μ - μHatZeta n ω|}) atTop (𝓝 0) := Iff.rfl

/-- Assumption 3.4: known true scale `σHat = σ₀`, i.i.d.
standard normal good errors, local uniform LLN, zero derivative at `0`, and right-shifted extreme
outliers `ε_j = max_{i ∈ ζ n} ε_i + ξ` (`ξ > 0`). -/
def IsAssumpNonConsistency (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (σHat : (n : ℕ) → Ω n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (σ₀ : ℝ) : Prop :=
  (∀ n ω, σHat n ω = σ₀) ∧ (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
  (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n)) ∧
  (∃ δ > 0, ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ μ ∈ Metric.ball (0 : ℝ) δ,
    η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) -
      ∫ x, ρ (x - μ) ∂gaussianReal 0 1|}) atTop (𝓝 0)) ∧
  HasDerivAt (fun μ ↦ ∫ x, ρ (x - μ) ∂gaussianReal 0 1) 0 0 ∧
  ∃ ξ > 0, ∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n,
    ε n ω j = (ζ n).sup' hζ (fun i ↦ ε n ω i) + ξ
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpNonConsistency`. -/
theorem isAssumpNonConsistency_def (P : (n : ℕ) → Measure (Ω n))
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (σHat : (n : ℕ) → Ω n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (ρ : ℝ → ℝ) (σ₀ : ℝ) :
    IsAssumpNonConsistency P ε σHat ζ ρ σ₀ = ((∀ n ω, σHat n ω = σ₀) ∧
      (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
      (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n)) ∧
      (∃ δ > 0, ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ μ ∈ Metric.ball (0 : ℝ) δ,
        η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) -
          ∫ x, ρ (x - μ) ∂gaussianReal 0 1|}) atTop (𝓝 0)) ∧
      HasDerivAt (fun μ ↦ ∫ x, ρ (x - μ) ∂gaussianReal 0 1) 0 0 ∧
      ∃ ξ > 0, ∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n,
        ε n ω j = (ζ n).sup' hζ (fun i ↦ ε n ω i) + ξ) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpNonConsistency`. -/
@[simp, grind =] theorem isAssumpNonConsistency_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {σ₀ : ℝ} :
    IsAssumpNonConsistency P ε σHat ζ ρ σ₀ ↔ (∀ n ω, σHat n ω = σ₀) ∧
      (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
      (∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) (gaussianReal 0 1) (P n)) ∧
      (∃ δ > 0, ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ μ ∈ Metric.ball (0 : ℝ) δ,
        η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i - μ) -
          ∫ x, ρ (x - μ) ∂gaussianReal 0 1|}) atTop (𝓝 0)) ∧
      HasDerivAt (fun μ ↦ ∫ x, ρ (x - μ) ∂gaussianReal 0 1) 0 0 ∧
      ∃ ξ > 0, ∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n,
        ε n ω j = (ζ n).sup' hζ (fun i ↦ ε n ω i) + ξ := Iff.rfl

/-- Assumption 3.5: every interior `p`-quantile (`0 < p < 1`)
of the uncontaminated errors `{ε_i : i ∈ ζ n}` is bounded in probability. -/
def IsAssumpIQRBounded (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → BoundedInProb P (fun n ω ↦ subsetQuantile (ζ n) (ε n ω) p)
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpIQRBounded`. -/
theorem isAssumpIQRBounded_def (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) : IsAssumpIQRBounded P ε ζ =
      ∀ p : ℝ, 0 < p → p < 1 → BoundedInProb P (fun n ω ↦ subsetQuantile (ζ n) (ε n ω) p) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpIQRBounded`. -/
@[simp, grind =] theorem isAssumpIQRBounded_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} :
    IsAssumpIQRBounded P ε ζ ↔
      ∀ p : ℝ, 0 < p → p < 1 → BoundedInProb P (fun n ω ↦ subsetQuantile (ζ n) (ε n ω) p) :=
  Iff.rfl

/-- Verbatim Assumption 3.6: i.i.d. good errors with
continuous CDF `F`, outliers `ε_j > max_{i ∈ ζ n} |ε_i|`, and left-outlier limit `ϱ`. -/
def IsAssumpScaleInconsistency (P : (n : ℕ) → Measure (Ω n)) (ε : (n : ℕ) → Ω n → Fin n → ℝ)
    (ζ : (n : ℕ) → Finset (Fin n)) (F : ℝ → ℝ) (lam ϱ : ℝ) : Prop :=
  IsCdf F ∧ Continuous F ∧ (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
    (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
    ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
  (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n, (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < ε n ω j) ∧
  0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpScaleInconsistency`. -/
theorem isAssumpScaleInconsistency_def (P : (n : ℕ) → Measure (Ω n))
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (F : ℝ → ℝ) (lam ϱ : ℝ) :
    IsAssumpScaleInconsistency P ε ζ F lam ϱ = (IsCdf F ∧ Continuous F ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
        (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
        ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
      (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n, (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < ε n ω j) ∧
      0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpScaleInconsistency`. -/
@[simp, grind =] theorem isAssumpScaleInconsistency_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ} {lam ϱ : ℝ} :
    IsAssumpScaleInconsistency P ε ζ F lam ϱ ↔ IsCdf F ∧ Continuous F ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
        (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
        ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
      (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n, (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < ε n ω j) ∧
      0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ := Iff.rfl

/-- Repaired Assumption 3.6: adds `StrictMonoOn F (F ⁻¹' Set.Ioo 0 1)`, replaces `ε_j > max |ε_i|`
by `|ε_j| > max |ε_i|`, and requires `min_{j ∉ ζ n} |ε_j| → +∞` in probability. -/
def IsAssumpScaleInconsistencySharp (P : (n : ℕ) → Measure (Ω n))
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (F : ℝ → ℝ)
    (lam ϱ : ℝ) : Prop :=
  IsCdf F ∧ Continuous F ∧ StrictMonoOn F (F ⁻¹' Set.Ioo 0 1) ∧
  (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
    (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
    ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
  (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n, (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < |ε n ω j|) ∧
  (∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0)) ∧
  0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ
/-- Unfolding identity for `Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp`. -/
theorem isAssumpScaleInconsistencySharp_def (P : (n : ℕ) → Measure (Ω n))
    (ε : (n : ℕ) → Ω n → Fin n → ℝ) (ζ : (n : ℕ) → Finset (Fin n)) (F : ℝ → ℝ) (lam ϱ : ℝ) :
    IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ =
      (IsCdf F ∧ Continuous F ∧ StrictMonoOn F (F ⁻¹' Set.Ioo 0 1) ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
        (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
        ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
      (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n,
        (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < |ε n ω j|) ∧
      (∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0)) ∧
      0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ) := rfl
/-- Characterization of `Papers.arxiv_2502_09145.IsAssumpScaleInconsistencySharp`. -/
@[simp, grind =] theorem isAssumpScaleInconsistencySharp_iff {P : (n : ℕ) → Measure (Ω n)}
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {F : ℝ → ℝ}
    {lam ϱ : ℝ} : IsAssumpScaleInconsistencySharp P ε ζ F lam ϱ ↔
      IsCdf F ∧ Continuous F ∧ StrictMonoOn F (F ⁻¹' Set.Ioo 0 1) ∧
      (∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ (∀ x, cdf Q x = F x) ∧
        (∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n)) ∧
        ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) ∧
      (∀ n ω, ∀ hζ : (ζ n).Nonempty, ∀ j ∉ ζ n,
        (ζ n).sup' hζ (fun i ↦ |ε n ω i|) < |ε n ω j|) ∧
      (∀ M : ℝ, Tendsto (fun n ↦ P n {ω | ∃ j ∉ ζ n, |ε n ω j| ≤ M}) atTop (𝓝 0)) ∧
      0 ≤ ϱ ∧ ϱ ≤ 1 - lam ∧ TendstoInProb P (fun n ω ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ \ ζ n, if ε n ω j < 0 then (1 : ℝ) else 0) ϱ := Iff.rfl

end ContaminationModel


end Papers.arxiv_2502_09145

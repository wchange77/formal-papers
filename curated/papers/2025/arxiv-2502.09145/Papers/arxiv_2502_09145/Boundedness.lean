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
public import Papers.arxiv_2502_09145.MeasurableSelection

/-!
# Boundedness of Location M-Estimators Under Contamination

Measurable selection of sample M-estimator minimizers under `IsMEstimatorLoss`, asymptotic
properties of good-sample events under `IsAssumpBoundedness`, outlier loss difference bounds, and
asymptotic boundedness in probability of location M-estimators under a fixed asymptotic proportion
of contaminated observations (`arXiv:2502.09145`).

## Main declarations

- `Papers.arxiv_2502_09145.exists_measurable_isMinOn_sampleLoss`: existence of a measurable global
  minimizer for `sampleLoss` under `IsMEstimatorLoss`.
- `Papers.arxiv_2502_09145.IsAssumpBoundedness.rhoTilde_mem_Icc_of_psiStar_eq_zero`: bounds
  `0 ≤ rhoTilde ς ∧ rhoTilde ς ≤ ρStar` in the redescending (`ψStar = 0`) case.
- `Papers.arxiv_2502_09145.IsAssumpBoundedness.two_sub_rhoTilde_div_pos_of_psiStar_eq_zero`:
  strict
  positivity `0 < 2 - rhoTilde ς / ρStar` in the redescending (`ψStar = 0`) case.
- `Papers.arxiv_2502_09145.IsAssumpBoundedness.tendsto_sampleAvg_rho_at_sigmaHat`: convergence in
  probability of the good-sample average loss evaluated at `σHat / σ₀` to `rhoTilde ς`.
- `Papers.arxiv_2502_09145.IsAssumpBoundedness.exists_eventually_measurable_good_set`: extraction
  of
  eventually large-probability measurable sets on which `σHat / σ₀`, the good-sample second
  moment, and the good-sample average loss are controlled.
- `Papers.arxiv_2502_09145.sampleLoss_outlier_diff_bound`: lower bound on outlier loss differences
  `ρ ((e - μ) / σHat) - ρ (e / σHat)`.
- `Papers.arxiv_2502_09145.mEstimator_bounded_normalized` and
  `Papers.arxiv_2502_09145.mEstimator_bounded`:
  asymptotic boundedness in probability of all sample M-estimator minimizers and existence of a
  measurable bounded-in-probability minimizer sequence.

## Source correspondence

- `\label{theorem-bounded}` in Section 3.2 and Appendix A of
  `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

- In the proof of `\label{theorem-bounded}`, `main.tex` line 554
  writes the strict inequality `r_j^μ > -ρ_* - ψ_* |μ| / \hat{σ}`, whereas equality holds in
  Case 1(c) and Case 2(a) when `ψ_* = 0` and `e / \hat{σ} = x_*`, `μ = e > 0`. The weak
  inequality `≥` holds unconditionally and still yields the strict bound `L_n(μ) > L`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2502_09145

/-! ### Measurable selection under `IsMEstimatorLoss` -/

/-- Existence of a measurable global minimizer for `sampleLoss ρ (y ω) (σHat ω)` when `ρ`
satisfies `IsMEstimatorLoss ρ xStar ρStar ψStar`, `1 ≤ n`, and `y` and `σHat` are measurable. -/
theorem exists_measurable_isMinOn_sampleLoss {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {y : Ω → Fin n → ℝ} {σHat : Ω → ℝ} {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hn : 1 ≤ n)
    (hy : Measurable y) (hσ : Measurable σHat) :
    ∃ T : Ω → ℝ, Measurable T ∧ ∀ ω, IsMinOn (sampleLoss ρ (y ω) (σHat ω)) Set.univ (T ω) := by
  have htail : (Tendsto ρ atTop atTop ∧ Tendsto ρ atBot atTop) ∨
      (∃ x₀ ρ₀ : ℝ, 0 < x₀ ∧ 0 < ρ₀ ∧ (∀ x : ℝ, ρ x ≤ ρ₀) ∧
        ∀ x : ℝ, x₀ ≤ |x| → ρ x = ρ₀) := by
    rcases lt_or_eq_of_le hρ.psiStar_nonneg with hψ | hψ
    · refine Or.inl ⟨tendsto_atTop_atTop.mpr fun b ↦ ?_, tendsto_atBot_atTop.mpr fun b ↦ ?_⟩
      · refine ⟨max xStar ((b - ρStar) / ψStar + xStar), fun x hx ↦ ?_⟩
        have hx_xStar : xStar ≤ x := (le_max_left _ _).trans hx
        have hx_pos : 0 ≤ x := hρ.xStar_pos.le.trans hx_xStar
        rw [hρ.tail_eq (hx_xStar.trans (le_abs_self x)), abs_of_nonneg hx_pos]
        have h1 : (b - ρStar) / ψStar ≤ x - xStar := by
          linarith [le_max_right xStar ((b - ρStar) / ψStar + xStar)]
        have h2 : b - ρStar ≤ (x - xStar) * ψStar := (div_le_iff₀ hψ).mp h1
        linarith
      · refine ⟨min (-xStar) (-((b - ρStar) / ψStar + xStar)), fun x hx ↦ ?_⟩
        have hx_neg_xStar : x ≤ -xStar := hx.trans (min_le_left _ _)
        have hx_neg : x ≤ 0 := hx_neg_xStar.trans (by linarith [hρ.xStar_pos])
        have hx_abs : xStar ≤ |x| := by rw [abs_of_nonpos hx_neg]; linarith
        rw [hρ.tail_eq hx_abs, abs_of_nonpos hx_neg]
        have h1 : (b - ρStar) / ψStar ≤ -x - xStar := by
          linarith [hx.trans (min_le_right (-xStar) (-((b - ρStar) / ψStar + xStar)))]
        have h2 : b - ρStar ≤ (-x - xStar) * ψStar := (div_le_iff₀ hψ).mp h1
        linarith
    · exact Or.inr ⟨xStar, ρStar, hρ.xStar_pos, hρ.rhoStar_pos,
        hρ.le_rhoStar_of_psiStar_eq_zero hψ.symm, fun x hx ↦ by
          rw [hρ.tail_eq hx, ← hψ, zero_mul, add_zero]⟩
  obtain ⟨T, hT_meas, hT_min⟩ := exists_measurable_isMinOn_sampleLoss_of_nonneg
    hn hy hσ hρ.continuous hρ.map_zero hρ.nonneg (fun _ hx ↦ hρ.pos_of_ne_zero hx) htail
  refine ⟨T, hT_meas, fun ω ↦ ?_⟩
  simpa only [sampleLoss_def] using hT_min ω

/-! ### Boundedness assumption helpers -/

section AssumpBoundednessHelpers

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
  {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ} {σ₀ ς : ℝ} {rhoTilde : ℝ → ℝ}

/-- In the redescending case (`ψStar = 0`), the limiting expected loss `rhoTilde ς` satisfies
`0 ≤ rhoTilde ς ∧ rhoTilde ς ≤ ρStar`. -/
theorem IsAssumpBoundedness.rhoTilde_mem_Icc_of_psiStar_eq_zero [∀ n, IsProbabilityMeasure (P n)]
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    {xStar ρStar ψStar lam : ℝ} (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hψ : ψStar = 0)
    (hζ : IsContaminationIndexSeq ζ lam) :
    0 ≤ rhoTilde ς ∧ rhoTilde ς ≤ ρStar := by
  obtain ⟨_, _, _, δ, hδ, _, hunif⟩ := (isAssumpBoundedness_iff).mp hbdd
  have hbound : ∀ η > 0, -η < rhoTilde ς ∧ rhoTilde ς < ρStar + η := by
    intro η hη
    have hsub (n : ℕ) :
        {ω | η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / ς) - rhoTilde ς|} ⊆
          {ω | ∃ α ∈ Metric.ball ς δ,
            η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α|} :=
      fun _ hω ↦ ⟨ς, Metric.mem_ball_self hδ, hω⟩
    have htend : Tendsto (fun n ↦ P n {ω | η ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / ς) - rhoTilde ς|}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif η hη)
        (fun _ ↦ bot_le) fun n ↦ measure_mono (hsub n)
    have hlt1 : ∀ᶠ n in atTop, P n {ω | η ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / ς) - rhoTilde ς|} < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨n, hn_ne, hn_lt⟩ := (hζ.eventually_nonempty.and hlt1).exists
    have hnot_univ : {ω | η ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / ς) - rhoTilde ς|} ≠ Set.univ := by
      intro heq
      rw [heq, measure_univ] at hn_lt
      exact lt_irrefl (1 : ℝ≥0∞) hn_lt
    obtain ⟨ω, hω⟩ : ∃ ω, ¬ (η ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / ς) - rhoTilde ς|) := by
      by_contra hfor
      push Not at hfor
      exact hnot_univ (Set.eq_univ_iff_forall.mpr hfor)
    have hlt := abs_lt.mp (not_le.mp hω)
    have hcard_pos : (0 : ℝ) < (ζ n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hn_ne)
    have havg_nonneg : 0 ≤ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / ς) :=
      mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _)
    have havg_le : ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / ς) ≤ ρStar := by
      have hsum : ∑ i ∈ ζ n, ρ (ε n ω i / ς) ≤ ((ζ n).card : ℝ) * ρStar := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun i _ ↦ hρ.le_rhoStar_of_psiStar_eq_zero hψ (ε n ω i / ς)
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hcard_pos.ne' ρStar)
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · by_contra hneg
    linarith [hbound (-rhoTilde ς) (neg_pos.mpr (not_le.mp hneg))]
  · by_contra hgt
    linarith [hbound (rhoTilde ς - ρStar) (sub_pos.mpr (not_le.mp hgt))]

/-- In the redescending case (`ψStar = 0`), `0 < 2 - rhoTilde ς / ρStar`. -/
theorem IsAssumpBoundedness.two_sub_rhoTilde_div_pos_of_psiStar_eq_zero
    [∀ n, IsProbabilityMeasure (P n)]
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    {xStar ρStar ψStar lam : ℝ} (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hψ : ψStar = 0)
    (hζ : IsContaminationIndexSeq ζ lam) :
    0 < 2 - rhoTilde ς / ρStar := by
  have hle := (hbdd.rhoTilde_mem_Icc_of_psiStar_eq_zero hρ hψ hζ).2
  have hdiv : rhoTilde ς / ρStar ≤ 1 := (div_le_one hρ.rhoStar_pos).mpr hle
  linarith

private lemma tendstoInProb_div_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → ℝ} {a c : ℝ}
    (hX : TendstoInProb P X (a * c)) (hc : c ≠ 0) :
    TendstoInProb P (fun n ω ↦ X n ω / c) a := by
  have hmul := hX.const_mul c⁻¹
  simpa only [inv_mul_eq_div, mul_left_comm c⁻¹ a c, inv_mul_cancel₀ hc, mul_one] using hmul

/-- Under `IsAssumpBoundedness`, the good-sample average loss evaluated at `σHat n ω / σ₀`
converges in probability to `rhoTilde ς`. -/
theorem IsAssumpBoundedness.tendsto_sampleAvg_rho_at_sigmaHat
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde) (hσ₀ : σ₀ ≠ 0) :
    TendstoInProb P
      (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀)))
      (rhoTilde ς) := by
  obtain ⟨_, hσ_tendsto, _, δ, hδ, hcont, hunif⟩ := (isAssumpBoundedness_iff).mp hbdd
  have hratio : TendstoInProb P (fun n ω ↦ σHat n ω / σ₀) ς :=
    tendstoInProb_div_const hσ_tendsto hσ₀
  rw [tendstoInProb_iff]
  intro η hη
  have hcontAt : ContinuousAt rhoTilde ς :=
    hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  obtain ⟨δ₁, hδ₁, hball_cont⟩ := Metric.continuousAt_iff.mp hcontAt (η / 2) (half_pos hη)
  let δ₂ : ℝ := min δ δ₁
  have hδ₂ : 0 < δ₂ := lt_min hδ hδ₁
  have hsum_zero : Tendsto (fun n ↦
      P n {ω | δ₂ ≤ |σHat n ω / σ₀ - ς|} +
      P n {ω | ∃ α ∈ Metric.ball ς δ,
        η / 2 ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendstoInProb_iff _ _ _).mp hratio δ₂ hδ₂).add (hunif (η / 2) (half_pos hη))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hnot
  let α : ℝ := σHat n ω / σ₀
  change η ≤ |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde ς| at hω
  have hdist_lt : dist α ς < δ₂ := by rw [Real.dist_eq]; exact hnot.1
  have hα_ball : α ∈ Metric.ball ς δ := hdist_lt.trans_le (min_le_left _ _)
  have hα_cont : |rhoTilde α - rhoTilde ς| < η / 2 := by
    rw [← Real.dist_eq]
    exact hball_cont (hdist_lt.trans_le (min_le_right _ _))
  have hα_unif : |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α| < η / 2 :=
    hnot.2 α hα_ball
  have htri : |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde ς| ≤
      |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / α) - rhoTilde α| +
      |rhoTilde α - rhoTilde ς| :=
    abs_sub_le _ _ _
  linarith

/-- Extraction of eventually large-probability measurable sets on which `σHat / σ₀` stays within
`η` of `ς`, the good-sample second moment stays below `C`, and the good-sample average loss at
`σHat / σ₀` stays within `η` of `rhoTilde ς`. -/
theorem IsAssumpBoundedness.exists_eventually_measurable_good_set
    [∀ n, IsProbabilityMeasure (P n)]
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hρ : Continuous ρ) (hσ₀ : σ₀ ≠ 0)
    (hε : ∀ n, Measurable (ε n)) (hσ : ∀ n, Measurable (σHat n))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n), MeasurableSet S ∧
      1 - δ < (P n).real S ∧ ∀ ω ∈ S,
        |σHat n ω / σ₀ - ς| < η ∧
        ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2 < C ∧
        |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀)) - rhoTilde ς| < η := by
  have hbdd' := (isAssumpBoundedness_iff).mp hbdd
  have hratio : TendstoInProb P (fun n ω ↦ σHat n ω / σ₀) ς :=
    tendstoInProb_div_const hbdd'.2.1 hσ₀
  have havg : TendstoInProb P
      (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀))) (rhoTilde ς) :=
    hbdd.tendsto_sampleAvg_rho_at_sigmaHat hσ₀
  obtain ⟨M, hM, hC_ev⟩ := boundedInProb_iff_lt_measureReal.mp hbdd'.2.2.1 (δ / 3) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC_ev
  have hratio_ev : ∀ᶠ n in atTop, (P n).real {ω | η ≤ |σHat n ω / σ₀ - ς|} < δ / 3 :=
    (tendstoInProb_iff_measureReal.mp hratio η hη).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hratio_ev
  have havg_ev : ∀ᶠ n in atTop, (P n).real {ω | η ≤ |((ζ n).card : ℝ)⁻¹ *
      ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀)) - rhoTilde ς|} < δ / 3 :=
    (tendstoInProb_iff_measureReal.mp havg η hη).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp havg_ev
  refine ⟨M + 1, by positivity, max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  let A : Set (Ω n) := {ω | |σHat n ω / σ₀ - ς| < η}
  let B : Set (Ω n) := {ω | ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2 < M + 1}
  let D : Set (Ω n) := {ω | |((ζ n).card : ℝ)⁻¹ *
    ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀)) - rhoTilde ς| < η}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (continuous_abs.measurable.comp (((hσ n).div_const σ₀).sub_const ς))
      measurable_const
  have hB_meas : MeasurableSet B := by
    refine measurableSet_lt (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _)
      measurable_const
    exact ((measurable_pi_apply i).comp (hε n)).pow_const 2
  have hD_meas : MeasurableSet D := by
    refine measurableSet_lt (continuous_abs.measurable.comp (Measurable.sub_const ?_ (rhoTilde ς)))
      measurable_const
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hρ.measurable.comp (((measurable_pi_apply i).comp (hε n)).div ((hσ n).div_const σ₀))
  have hS_meas : MeasurableSet (A ∩ B ∩ D) := (hA_meas.inter hB_meas).inter hD_meas
  have hA_compl : (P n).real Aᶜ < δ / 3 := by
    have hAc : Aᶜ = {ω | η ≤ |σHat n ω / σ₀ - ς|} := by ext ω; simp [A]
    rw [hAc]
    exact hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hB_compl : (P n).real Bᶜ < δ / 3 := by
    have hsub : Bᶜ ⊆ {ω | M < |((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2|} := by
      intro ω hω
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      have hnn : 0 ≤ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [abs_of_nonneg hnn]
      linarith
    exact (measureReal_mono hsub).trans_lt (hN₁ n (le_trans (le_max_left _ _) hn))
  have hD_compl : (P n).real Dᶜ < δ / 3 := by
    have hDc : Dᶜ = {ω | η ≤ |((ζ n).card : ℝ)⁻¹ *
        ∑ i ∈ ζ n, ρ (ε n ω i / (σHat n ω / σ₀)) - rhoTilde ς|} := by
      ext ω; simp [D]
    rw [hDc]
    exact hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hcompl_lt : (P n).real (A ∩ B ∩ D)ᶜ < δ := by
    have hsub : (A ∩ B ∩ D)ᶜ ⊆ Aᶜ ∪ Bᶜ ∪ Dᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and] at hω ⊢
      tauto
    have h1 := (measureReal_mono hsub (measure_ne_top (P n) _)).trans
      (measureReal_union_le (μ := P n) (Aᶜ ∪ Bᶜ) Dᶜ)
    have h2 := add_le_add (measureReal_union_le (μ := P n) Aᶜ Bᶜ) (le_refl ((P n).real Dᶜ))
    linarith
  have hS_prob : 1 - δ < (P n).real (A ∩ B ∩ D) := by
    have hadd := measureReal_add_measureReal_compl (μ := P n) hS_meas
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
    change (P n (A ∩ B ∩ D)).toReal + (P n).real (A ∩ B ∩ D)ᶜ = 1 at hadd
    rw [measureReal_def]
    linarith
  exact ⟨A ∩ B ∩ D, hS_meas, hS_prob, fun ω ⟨⟨hωA, hωB⟩, hωD⟩ ↦ ⟨hωA, hωB, hωD⟩⟩

end AssumpBoundednessHelpers

/-! ### Outlier loss difference bound and Boundedness Theorem -/

/-- Pointwise lower bound on the outlier loss difference `ρ ((e - μ) / σHat) - ρ (e / σHat)`
under `IsMEstimatorLoss` when `0 < σHat`. -/
theorem sampleLoss_outlier_diff_bound {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) {σHat : ℝ} (hσ : 0 < σHat) (e μ : ℝ) :
    -ρStar - ψStar * |μ| / σHat ≤ ρ ((e - μ) / σHat) - ρ (e / σHat) := by
  wlog hμ : 0 ≤ μ generalizing e μ
  · have h := this (-e) (-μ) (by linarith)
    rw [show (-e - -μ) / σHat = -((e - μ) / σHat) by ring,
      show -e / σHat = -(e / σHat) by ring, hρ.even, hρ.even, abs_neg] at h
    exact h
  let a : ℝ := (e - μ) / σHat
  let b : ℝ := e / σHat
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hσ.le
  have hba_eq : b - a = |μ| / σHat := by
    rw [abs_of_nonneg hμ]; dsimp only [a, b]; ring
  suffices hdiff : ρ b - ρ a ≤ ρStar + ψStar * (b - a) by
    rw [hba_eq] at hdiff
    linarith [show ψStar * (|μ| / σHat) = ψStar * |μ| / σHat by ring]
  rcases lt_or_ge b (-xStar) with hb_lt | hb_ge
  · have ha_neg : a < 0 := hab.trans_lt (hb_lt.trans (by linarith [hρ.xStar_pos]))
    have hb_neg : b < 0 := hb_lt.trans (by linarith [hρ.xStar_pos])
    have ha_abs : xStar ≤ |a| := by rw [abs_of_neg ha_neg]; linarith
    have hb_abs : xStar ≤ |b| := by rw [abs_of_neg hb_neg]; linarith
    rw [hρ.tail_eq hb_abs, hρ.tail_eq ha_abs, abs_of_neg hb_neg, abs_of_neg ha_neg]
    have hnonpos : ψStar * (-b - xStar) - ψStar * (-a - xStar) ≤ 0 := by
      rw [show ψStar * (-b - xStar) - ψStar * (-a - xStar) = -(ψStar * (b - a)) by ring]
      exact neg_nonpos.mpr (mul_nonneg hρ.psiStar_nonneg (sub_nonneg.mpr hab))
    have hnn : 0 ≤ ρStar + ψStar * (b - a) :=
      add_nonneg hρ.rhoStar_pos.le (mul_nonneg hρ.psiStar_nonneg (sub_nonneg.mpr hab))
    linarith
  · rcases le_or_gt b xStar with hb_le | hb_gt
    · have hb_abs : |b| ≤ xStar := abs_le.mpr ⟨hb_ge, hb_le⟩
      have h1 : ρ b ≤ ρStar := hρ.le_rhoStar_of_abs_le hb_abs
      have h2 : 0 ≤ ρ a := hρ.nonneg a
      have h3 : 0 ≤ ψStar * (b - a) := mul_nonneg hρ.psiStar_nonneg (sub_nonneg.mpr hab)
      linarith
    · have hb_pos : 0 ≤ b := hρ.xStar_pos.le.trans hb_gt.le
      have hb_abs : xStar ≤ |b| := by rw [abs_of_nonneg hb_pos]; exact hb_gt.le
      rw [hρ.tail_eq hb_abs, abs_of_nonneg hb_pos]
      rcases le_or_gt xStar a with ha_ge | ha_lt
      · have ha_pos : 0 ≤ a := hρ.xStar_pos.le.trans ha_ge
        have ha_abs : xStar ≤ |a| := by rw [abs_of_nonneg ha_pos]; exact ha_ge
        rw [hρ.tail_eq ha_abs, abs_of_nonneg ha_pos]
        linarith [hρ.rhoStar_pos]
      · have h1 : ψStar * (b - xStar) ≤ ψStar * (b - a) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ.psiStar_nonneg
        linarith [hρ.nonneg a]

private lemma sampleLoss_sub_zero_lower_bound {ρ : ℝ → ℝ} {xStar ρStar ψStar : ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) {n : ℕ} {ζ : Finset (Fin n)}
    (hζ_ne : ζ.Nonempty) (e : Fin n → ℝ) {σHat A₀ B₀ μ : ℝ}
    (hσ_pos : 0 < σHat) (hA₀ : 0 < A₀) (hB₀ : xStar + A₀ / σHat ≤ B₀)
    (hμ_gt : σHat * B₀ < |μ|) :
    let h : ℝ := (ζ.card : ℝ)
    let C_n : ℝ := h⁻¹ * ∑ i ∈ ζ, (e i) ^ 2
    let rhoHat : ℝ := h⁻¹ * ∑ i ∈ ζ, ρ (e i / σHat)
    (2 - (n : ℝ) / h - C_n / A₀ ^ 2) * (ρStar + ψStar * |μ| / σHat) - rhoHat -
        (1 - C_n / A₀ ^ 2) * ψStar * (xStar + A₀ / σHat) ≤
      (sampleLoss ρ e σHat μ - sampleLoss ρ e σHat 0) / h := by
  dsimp only
  set h : ℝ := (ζ.card : ℝ)
  set C_n : ℝ := h⁻¹ * ∑ i ∈ ζ, (e i) ^ 2
  set rhoHat : ℝ := h⁻¹ * ∑ i ∈ ζ, ρ (e i / σHat)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  have hsplit_μ : sampleLoss ρ e σHat μ =
      (∑ i ∈ ζ, ρ ((e i - μ) / σHat)) + ∑ j ∈ ζᶜ, ρ ((e j - μ) / σHat) := by
    rw [sampleLoss_apply, ← Finset.sum_add_sum_compl ζ]
  have hsplit_0 : sampleLoss ρ e σHat 0 =
      (∑ i ∈ ζ, ρ (e i / σHat)) + ∑ j ∈ ζᶜ, ρ (e j / σHat) := by
    simp only [sampleLoss_apply, sub_zero, ← Finset.sum_add_sum_compl ζ]
  have hdiff_split : sampleLoss ρ e σHat μ - sampleLoss ρ e σHat 0 =
      (∑ j ∈ ζᶜ, (ρ ((e j - μ) / σHat) - ρ (e j / σHat))) +
      ((∑ i ∈ ζ, ρ ((e i - μ) / σHat)) - ∑ i ∈ ζ, ρ (e i / σHat)) := by
    rw [hsplit_μ, hsplit_0, Finset.sum_sub_distrib]; ring
  have hout : -(↑(ζᶜ.card) : ℝ) * (ρStar + ψStar * |μ| / σHat) ≤
      ∑ j ∈ ζᶜ, (ρ ((e j - μ) / σHat) - ρ (e j / σHat)) := by
    have hsum : ∑ _j ∈ ζᶜ, (-ρStar - ψStar * |μ| / σHat) ≤
        ∑ j ∈ ζᶜ, (ρ ((e j - μ) / σHat) - ρ (e j / σHat)) :=
      Finset.sum_le_sum fun j _ ↦ sampleLoss_outlier_diff_bound hρ hσ_pos (e j) μ
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hcard_compl : (ζᶜ.card : ℝ) / h = (n : ℝ) / h - 1 := by
    have hle : ζ.card ≤ n := by simpa using Finset.card_le_univ ζ
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, sub_div, div_self hh_pos.ne']
  have hout_div : -((n : ℝ) / h - 1) * (ρStar + ψStar * |μ| / σHat) ≤
      (∑ j ∈ ζᶜ, (ρ ((e j - μ) / σHat) - ρ (e j / σHat))) / h := by
    have h1 := div_le_div_of_nonneg_right hout hh_pos.le
    rwa [neg_mul, neg_div, mul_div_right_comm, hcard_compl, ← neg_mul] at h1
  let L : ℝ := ρStar + ψStar * (|μ| / σHat - A₀ / σHat - xStar)
  have hL_ge : ρStar ≤ L := by
    have hB_lt : B₀ < |μ| / σHat := (lt_div_iff₀' hσ_pos).mpr hμ_gt
    have hpos : 0 ≤ |μ| / σHat - A₀ / σHat - xStar := by linarith
    exact le_add_of_nonneg_right (mul_nonneg hρ.psiStar_nonneg hpos)
  have hL_nn : 0 ≤ L := hρ.rhoStar_pos.le.trans hL_ge
  have hgood_pt (i : Fin n) :
      (if |e i| ≤ A₀ then (1 : ℝ) else 0) * L ≤ ρ ((e i - μ) / σHat) := by
    by_cases hi : |e i| ≤ A₀
    · rw [ite_eq_left hi, one_mul]
      have htri : |μ| - |e i| ≤ |e i - μ| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub μ (e i)
      have hB_lt : B₀ < |μ| / σHat := (lt_div_iff₀' hσ_pos).mpr hμ_gt
      have hdiv : |μ| / σHat - A₀ / σHat ≤ |(e i - μ) / σHat| := by
        rw [abs_div, abs_of_pos hσ_pos, ← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hσ_pos.le
      have hx_le : xStar ≤ |(e i - μ) / σHat| := by linarith
      have harg : |μ| / σHat - A₀ / σHat - xStar ≤ |(e i - μ) / σHat| - xStar := by linarith
      rw [hρ.tail_eq hx_le]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left harg hρ.psiStar_nonneg)
    · rw [ite_eq_right hi, zero_mul]
      exact hρ.nonneg _
  have hind_le (i : Fin n) : 1 - (e i) ^ 2 / A₀ ^ 2 ≤ if |e i| ≤ A₀ then (1 : ℝ) else 0 := by
    by_cases hi : |e i| ≤ A₀
    · rw [ite_eq_left hi]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [ite_eq_right hi]
      have hlt : A₀ < |e i| := not_le.mp hi
      have hsq : A₀ ^ 2 < (e i) ^ 2 := by
        rw [← sq_abs (e i)]
        nlinarith [hA₀]
      have hdiv_gt : 1 < (e i) ^ 2 / A₀ ^ 2 := (one_lt_div (sq_pos_of_pos hA₀)).mpr hsq
      linarith
  have hcount : 1 - C_n / A₀ ^ 2 ≤ h⁻¹ * ∑ i ∈ ζ, (if |e i| ≤ A₀ then (1 : ℝ) else 0) := by
    have hsum1 : ∑ i ∈ ζ, (1 - (e i) ^ 2 / A₀ ^ 2) ≤
        ∑ i ∈ ζ, (if |e i| ≤ A₀ then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun i _ ↦ hind_le i
    have hsum2 : ∑ i ∈ ζ, (1 - (e i) ^ 2 / A₀ ^ 2) = h - (∑ i ∈ ζ, (e i) ^ 2) / A₀ ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, h]
    have hmul := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hh_pos.le)
    rw [hsum2, mul_sub, inv_mul_cancel₀ hh_pos.ne',
      show h⁻¹ * ((∑ i ∈ ζ, (e i) ^ 2) / A₀ ^ 2) = C_n / A₀ ^ 2 by dsimp only [C_n]; ring] at hmul
    exact hmul
  have hgood_sum : (1 - C_n / A₀ ^ 2) * L ≤ (∑ i ∈ ζ, ρ ((e i - μ) / σHat)) / h := by
    have h1 := mul_le_mul_of_nonneg_right hcount hL_nn
    have h2 : (∑ i ∈ ζ, (if |e i| ≤ A₀ then (1 : ℝ) else 0)) * L ≤
        ∑ i ∈ ζ, ρ ((e i - μ) / σHat) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hgood_pt i
    have h3 : (h⁻¹ * ∑ i ∈ ζ, (if |e i| ≤ A₀ then (1 : ℝ) else 0)) * L ≤
        (∑ i ∈ ζ, ρ ((e i - μ) / σHat)) / h := by
      rw [mul_assoc, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hh_pos.le)
    exact h1.trans h3
  have hgood_diff : (1 - C_n / A₀ ^ 2) * L - rhoHat ≤
      ((∑ i ∈ ζ, ρ ((e i - μ) / σHat)) - ∑ i ∈ ζ, ρ (e i / σHat)) / h := by
    rw [sub_div]
    have hrho_eq : (∑ i ∈ ζ, ρ (e i / σHat)) / h = rhoHat := by dsimp only [rhoHat]; ring
    linarith
  rw [hdiff_split, add_div]
  have halg : (2 - (n : ℝ) / h - C_n / A₀ ^ 2) * (ρStar + ψStar * |μ| / σHat) - rhoHat -
      (1 - C_n / A₀ ^ 2) * ψStar * (xStar + A₀ / σHat) =
      -((n : ℝ) / h - 1) * (ρStar + ψStar * |μ| / σHat) + ((1 - C_n / A₀ ^ 2) * L - rhoHat) := by
    dsimp only [L]; ring
  linarith

private lemma boundedInProb_of_part1_and_measurable_min
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {f : (n : ℕ) → Ω n → ℝ → ℝ}
    (hpart1 : ∀ δ > 0, ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - δ < (P n).real S ∧ ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (f n ω) Set.univ μ →
        |μ| ≤ B)
    (hmin : ∀ n, 1 ≤ n → ∃ T : Ω n → ℝ, Measurable T ∧ ∀ ω, IsMinOn (f n ω) Set.univ (T ω)) :
    ∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω, IsMinOn (f n ω) Set.univ (μHat n ω)) ∧
      BoundedInProb P μHat := by
  classical
  let μHat : (n : ℕ) → Ω n → ℝ := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hmin n hn) else fun _ ↦ 0
  have hmeas : ∀ n, 1 ≤ n → Measurable (μHat n) := fun n hn ↦ by
    dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).1
  have hisMin : ∀ n, 1 ≤ n → ∀ ω, IsMinOn (f n ω) Set.univ (μHat n ω) := fun n hn ω ↦ by
    dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).2 ω
  refine ⟨μHat, hmeas, hisMin, ?_⟩
  rw [boundedInProb_iff]
  intro δ hδ
  obtain ⟨B, hB, n₀, hn₀⟩ := hpart1 δ hδ
  refine ⟨B, hB, eventually_atTop.mpr ⟨max 1 n₀, fun n hn ↦ ?_⟩⟩
  obtain ⟨S, hS_meas, hS_prob, hS_bdd⟩ := hn₀ n ((le_max_right 1 n₀).trans hn)
  have hsub : {ω | B < |μHat n ω|} ⊆ Sᶜ := fun ω hω hmem ↦ by
    rw [Set.mem_ofPred_eq] at hω
    exact not_le_of_gt hω (hS_bdd ω hmem _ (hisMin n ((le_max_left 1 n₀).trans hn) ω))
  have hcompl_lt : (P n).real Sᶜ < δ := by
    have hadd := measureReal_add_measureReal_compl (μ := P n) hS_meas
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
    rw [measureReal_def] at hS_prob ⊢
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hcompl_lt.le

private lemma mEstimator_bounded_normalized_part1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ 1 ς rhoTilde)
    (hcase : (0 < ψStar ∧ 1 / 2 < lam) ∨ (ψStar = 0 ∧ 1 / (2 - rhoTilde ς / ρStar) < lam)) :
    ∀ δ > 0, ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - δ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ → |μ| ≤ B := by
  have hς : 0 < ς := hbdd.1
  intro δ hδ
  have hη_spec : ∃ η > 0, η ≤ ς / 2 ∧
      ((0 < ψStar ∧ 3 * η ≤ 2 - 1 / lam) ∨
        (ψStar = 0 ∧ (2 * ρStar + 2) * η ≤ (2 - 1 / lam) * ρStar - rhoTilde ς)) := by
    rcases hcase with ⟨hψ, hlam⟩ | ⟨hψ, hlam⟩
    · have h2 : 0 < 2 - 1 / lam := by
        have hinv : 1 / lam < 2 := by rw [div_lt_iff₀ hζ.lam_pos]; linarith
        linarith
      refine ⟨min (ς / 2) ((2 - 1 / lam) / 3), lt_min (half_pos hς) (by positivity),
        min_le_left _ _, Or.inl ⟨hψ, by linarith [min_le_right (ς / 2) ((2 - 1 / lam) / 3)]⟩⟩
    · have hpos : 0 < 2 - rhoTilde ς / ρStar :=
        hbdd.two_sub_rhoTilde_div_pos_of_psiStar_eq_zero hρ hψ hζ
      have hinv : 1 / lam < 2 - rhoTilde ς / ρStar := by
        rw [div_lt_iff₀ hζ.lam_pos]
        have h1 := (div_lt_iff₀ hpos).mp hlam
        linarith
      have hgap : 0 < (2 - 1 / lam) * ρStar - rhoTilde ς := by
        have h1 : (1 / lam) * ρStar < (2 - rhoTilde ς / ρStar) * ρStar :=
          mul_lt_mul_of_pos_right hinv hρ.rhoStar_pos
        rw [sub_mul, div_mul_cancel₀ _ hρ.rhoStar_pos.ne'] at h1
        linarith
      let η : ℝ := min (ς / 2) (((2 - 1 / lam) * ρStar - rhoTilde ς) / (2 * ρStar + 2))
      have hdenom : 0 < 2 * ρStar + 2 := by linarith [hρ.rhoStar_pos]
      refine ⟨η, lt_min (half_pos hς) (div_pos hgap hdenom), min_le_left _ _, Or.inr ⟨hψ, ?_⟩⟩
      have hle := mul_le_mul_of_nonneg_left
        (min_le_right (ς / 2) (((2 - 1 / lam) * ρStar - rhoTilde ς) / (2 * ρStar + 2)))
        hdenom.le
      rwa [mul_div_cancel₀ _ hdenom.ne'] at hle
  obtain ⟨η, hη_pos, hη_half, hη_case⟩ := hη_spec
  obtain ⟨C, hC_pos, n₁, hn₁⟩ := hbdd.exists_eventually_measurable_good_set
    hρ.continuous one_ne_zero hε_meas hσ_meas hδ hη_pos
  let A₀ : ℝ := max 1 (√(C / η) + 1)
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCA₀ : C / A₀ ^ 2 < η := by
    have hsqrt_lt : √(C / η) < A₀ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hsq : C / η < A₀ ^ 2 := by
      have h1 : √(C / η) ^ 2 < A₀ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (C / η), hA₀_pos]) hsqrt_lt
      rwa [Real.sq_sqrt (div_nonneg hC_pos.le hη_pos.le)] at h1
    exact (div_lt_iff₀ (sq_pos_of_pos hA₀_pos)).mpr
      ((div_lt_iff₀ hη_pos).mp hsq |>.trans_eq (mul_comm _ _))
  have hB₀_spec : ∃ B₀ > 0, xStar + A₀ / (ς / 2) ≤ B₀ ∧
      ((0 < ψStar ∧ rhoTilde ς + η + ψStar * (xStar + A₀ / (ς / 2)) <
          η * (ρStar + ψStar * B₀)) ∨ ψStar = 0) := by
    rcases hη_case with ⟨hψ, _⟩ | ⟨hψ, _⟩
    · let K : ℝ := xStar + A₀ / (ς / 2)
      have hK_pos : 0 < K := by positivity [hρ.xStar_pos]
      let B₀ : ℝ := max K ((rhoTilde ς + η + ψStar * K) / (η * ψStar) + 1)
      refine ⟨B₀, lt_of_lt_of_le hK_pos (le_max_left _ _), le_max_left _ _, Or.inl ⟨hψ, ?_⟩⟩
      have h1 : (rhoTilde ς + η + ψStar * K) / (η * ψStar) ≤ B₀ - 1 := by
        linarith [le_max_right K ((rhoTilde ς + η + ψStar * K) / (η * ψStar) + 1)]
      have h2 : rhoTilde ς + η + ψStar * K ≤ (B₀ - 1) * (η * ψStar) :=
        (div_le_iff₀ (mul_pos hη_pos hψ)).mp h1
      dsimp only [K] at h2
      have h3 : (B₀ - 1) * (η * ψStar) = η * (ψStar * B₀) - η * ψStar := by ring
      have h4 : η * (ρStar + ψStar * B₀) = η * ρStar + η * (ψStar * B₀) := by ring
      linarith [mul_pos hη_pos hρ.rhoStar_pos, mul_pos hη_pos hψ]
    · exact ⟨xStar + A₀ / (ς / 2), by positivity [hρ.xStar_pos], le_rfl, Or.inr hψ⟩
  obtain ⟨B₀, hB₀_pos, hB₀_ge, hB₀_case⟩ := hB₀_spec
  let B : ℝ := (3 * ς / 2) * B₀
  have hB_pos : 0 < B := by positivity
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp hζ.eventually_nonempty
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp
    (hζ.tendsto_inv_ratio.eventually (gt_mem_nhds (lt_add_of_pos_right lam⁻¹ hη_pos)))
  refine ⟨B, hB_pos, max n₁ (max n₂ n₃), fun n hn ↦ ?_⟩
  obtain ⟨S, hS_meas, hS_prob, hS_good⟩ := hn₁ n ((le_max_left _ _).trans hn)
  have hζ_ne : (ζ n).Nonempty := hn₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hratio_lt : (n : ℝ) / ((ζ n).card : ℝ) < 1 / lam + η := by
    simpa [one_div] using hn₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  refine ⟨S, hS_meas, hS_prob, fun ω hω μ hμ_min ↦ ?_⟩
  by_contra hμ_gt
  have hμ_gt' : B < |μ| := not_le.mp hμ_gt
  obtain ⟨hωσ, hωC, hωrho⟩ := hS_good ω hω
  rw [div_one] at hωσ hωrho
  have hσ_lo : ς / 2 < σHat n ω := by linarith [(abs_lt.mp hωσ).1]
  have hσ_pos : 0 < σHat n ω := lt_trans (half_pos hς) hσ_lo
  have hσ_hi : σHat n ω < 3 * ς / 2 := by linarith [(abs_lt.mp hωσ).2]
  have hμ_σB₀ : σHat n ω * B₀ < |μ| :=
    (mul_lt_mul_of_pos_right hσ_hi hB₀_pos).trans hμ_gt'
  have hB₀_σ : xStar + A₀ / σHat n ω ≤ B₀ := by
    have hdiv : A₀ / σHat n ω ≤ A₀ / (ς / 2) :=
      div_le_div_of_nonneg_left hA₀_pos.le (half_pos hς) hσ_lo.le
    linarith
  have hlb := sampleLoss_sub_zero_lower_bound hρ hζ_ne (ε n ω) hσ_pos hA₀_pos hB₀_σ hμ_σB₀
  set h : ℝ := ((ζ n).card : ℝ)
  set C_n : ℝ := h⁻¹ * ∑ i ∈ ζ n, (ε n ω i) ^ 2
  set rhoHat : ℝ := h⁻¹ * ∑ i ∈ ζ n, ρ (ε n ω i / σHat n ω)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  have hC_nn : 0 ≤ C_n :=
    mul_nonneg (inv_nonneg.mpr hh_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hCA_lt : C_n / A₀ ^ 2 < η :=
    (div_lt_div_of_pos_right hωC (sq_pos_of_pos hA₀_pos)).trans hCA₀
  have hrho_lt : rhoHat < rhoTilde ς + η := by linarith [(abs_lt.mp hωrho).2]
  have hloss_le : (sampleLoss ρ (ε n ω) (σHat n ω) μ -
      sampleLoss ρ (ε n ω) (σHat n ω) 0) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hμ_min (Set.mem_univ 0))) hh_pos.le
  have hpos_lb : 0 < (2 - (n : ℝ) / h - C_n / A₀ ^ 2) * (ρStar + ψStar * |μ| / σHat n ω) -
      rhoHat - (1 - C_n / A₀ ^ 2) * ψStar * (xStar + A₀ / σHat n ω) := by
    rcases hB₀_case with ⟨hψ_pos, hB₀_ineq⟩ | hψ_zero
    · obtain ⟨hψ', hlam_η⟩ := hη_case.resolve_right (fun ⟨h0, _⟩ ↦ hψ_pos.ne' h0)
      have hcoef : η < 2 - (n : ℝ) / h - C_n / A₀ ^ 2 := by linarith
      have hterm1 : η * (ρStar + ψStar * B₀) <
          (2 - (n : ℝ) / h - C_n / A₀ ^ 2) * (ρStar + ψStar * |μ| / σHat n ω) := by
        have harg : ρStar + ψStar * B₀ < ρStar + ψStar * |μ| / σHat n ω := by
          have h1 : B₀ < |μ| / σHat n ω := (lt_div_iff₀' hσ_pos).mpr hμ_σB₀
          have h1' : ψStar * B₀ < ψStar * (|μ| / σHat n ω) := mul_lt_mul_of_pos_left h1 hψ_pos
          rw [mul_div_assoc'] at h1'
          linarith
        exact mul_lt_mul hcoef harg.le (by positivity [hρ.rhoStar_pos, hψ_pos, hB₀_pos])
          (by linarith)
      have h1C : 1 - C_n / A₀ ^ 2 ≤ 1 := sub_le_self _ (div_nonneg hC_nn (sq_nonneg _))
      have hterm2 : (1 - C_n / A₀ ^ 2) * ψStar * (xStar + A₀ / σHat n ω) ≤
          ψStar * (xStar + A₀ / (ς / 2)) := by
        have hdiv : A₀ / σHat n ω ≤ A₀ / (ς / 2) :=
          div_le_div_of_nonneg_left hA₀_pos.le (half_pos hς) hσ_lo.le
        have hprod1 : (1 - C_n / A₀ ^ 2) * ψStar ≤ ψStar := by nlinarith
        have hnonneg : 0 ≤ xStar + A₀ / σHat n ω := by positivity [hρ.xStar_pos]
        nlinarith
      linarith
    · have hgap_η : (2 * ρStar + 2) * η ≤ (2 - 1 / lam) * ρStar - rhoTilde ς := by
        rcases hη_case with ⟨hpos, _⟩ | ⟨_, h⟩
        · exact absurd hψ_zero hpos.ne'
        · exact h
      have hcoef : 2 - 1 / lam - 2 * η < 2 - (n : ℝ) / h - C_n / A₀ ^ 2 := by linarith
      have hmul : (2 - 1 / lam - 2 * η) * ρStar <
          (2 - (n : ℝ) / h - C_n / A₀ ^ 2) * ρStar :=
        mul_lt_mul_of_pos_right hcoef hρ.rhoStar_pos
      rw [hψ_zero, zero_mul, zero_div, add_zero, mul_zero, zero_mul, sub_zero]
      linarith
  linarith

/-- Normalized Boundedness Theorem (`\label{theorem-bounded}` with `μ₀ = 0, σ₀ = 1`): for large
`n`, high-probability measurable sets exist on which all sample M-estimator minimizers are
uniformly bounded, and a measurable minimizer sequence exists that is bounded in probability. -/
theorem mEstimator_bounded_normalized
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ 1 ς rhoTilde)
    (hcase : (0 < ψStar ∧ 1 / 2 < lam) ∨ (ψStar = 0 ∧ 1 / (2 - rhoTilde ς / ρStar) < lam)) :
    (∀ δ > 0, ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - δ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ → |μ| ≤ B) ∧
    (∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ (μHat n ω)) ∧
      BoundedInProb P μHat) := by
  have hpart1 := mEstimator_bounded_normalized_part1 hρ hζ hε_meas hσ_meas hbdd hcase
  refine ⟨hpart1, boundedInProb_of_part1_and_measurable_min hpart1 fun n hn ↦ ?_⟩
  exact exists_measurable_isMinOn_sampleLoss hρ hn (hε_meas n) (hσ_meas n)

/-- Boundedness Theorem: for large `n`, high-probability measurable sets
exist on which all sample M-estimator minimizers are uniformly bounded, and a measurable minimizer
sequence exists that is bounded in probability. -/
theorem mEstimator_bounded
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ψStar : ℝ} (μ₀ : ℝ) {σ₀ ς lam : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar ψStar) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hcase : (0 < ψStar ∧ 1 / 2 < lam) ∨ (ψStar = 0 ∧ 1 / (2 - rhoTilde ς / ρStar) < lam)) :
    (∀ δ > 0, ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - δ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          |μ| ≤ B) ∧
    (∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω)) ∧
      BoundedInProb P μHat) := by
  let σHat' : (n : ℕ) → Ω n → ℝ := fun n ω ↦ σHat n ω / σ₀
  have hσ'_meas : ∀ n, Measurable (σHat' n) := fun n ↦ (hσ_meas n).div_const σ₀
  have hbdd' : IsAssumpBoundedness P ε σHat' ζ ρ 1 ς rhoTilde := by
    obtain ⟨hς, hσ_tend, hC, hrest⟩ := (isAssumpBoundedness_iff).mp hbdd
    rw [isAssumpBoundedness_iff]
    refine ⟨hς, ?_, hC, hrest⟩
    simpa only [mul_one] using tendstoInProb_div_const hσ_tend hσ₀.ne'
  obtain ⟨hnorm1, νHat, hν_meas, hν_min, hν_bdd⟩ :=
    mEstimator_bounded_normalized hρ hζ hε_meas hσ'_meas hbdd' hcase
  refine ⟨?_, ?_⟩
  · intro δ hδ
    obtain ⟨B₀, hB₀, n₀, hn₀⟩ := hnorm1 δ hδ
    refine ⟨|μ₀| + σ₀ * B₀, by positivity, n₀, fun n hn ↦ ?_⟩
    obtain ⟨S, hS_meas, hS_prob, hS_bdd⟩ := hn₀ n hn
    refine ⟨S, hS_meas, hS_prob, fun ω hω μ hμ_min ↦ ?_⟩
    have hν_min' : IsMinOn (sampleLoss ρ (ε n ω) (σHat' n ω)) Set.univ ((μ - μ₀) / σ₀) := by
      intro ν _
      change sampleLoss ρ (ε n ω) (σHat' n ω) ((μ - μ₀) / σ₀) ≤
        sampleLoss ρ (ε n ω) (σHat' n ω) ν
      have h1 : sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) μ ≤
          sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) (μ₀ + σ₀ * ν) :=
        hμ_min (Set.mem_univ (μ₀ + σ₀ * ν))
      rw [sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) μ,
        sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) (μ₀ + σ₀ * ν),
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1
      exact h1
    have hle := hS_bdd ω hω ((μ - μ₀) / σ₀) hν_min'
    rw [abs_div, abs_of_pos hσ₀, div_le_iff₀ hσ₀] at hle
    have htri : |μ| ≤ |μ - μ₀| + |μ₀| := by
      simpa only [sub_add_cancel] using abs_add_le (μ - μ₀) μ₀
    linarith
  · refine ⟨fun n ω ↦ μ₀ + σ₀ * νHat n ω, ?_, ?_, ?_⟩
    · intro n hn
      exact measurable_const.add (measurable_const.mul (hν_meas n hn))
    · intro n hn ω μ' _
      change sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) (μ₀ + σ₀ * νHat n ω) ≤
        sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω) μ'
      rw [sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) (μ₀ + σ₀ * νHat n ω),
        sampleLoss_location_scale ρ (ε n ω) μ₀ hσ₀.ne' (σHat n ω) μ',
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']
      exact hν_min n hn ω (Set.mem_univ _)
    · exact (boundedInProb_const P μ₀).add (hν_bdd.const_mul σ₀)

end Papers.arxiv_2502_09145

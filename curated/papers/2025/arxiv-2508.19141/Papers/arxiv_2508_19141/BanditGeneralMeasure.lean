module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Chiariotti, Andrea Zanella, "A
   Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning",
   arXiv:2508.19141 (v1), https://arxiv.org/abs/2508.19141. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19141.BanditLearning
public import Papers.arxiv_2508_19141.ContinuousDomain
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): General Finite-Variance Measure-Theoretic Theorem 4

Extension of Theorem 4 (`th:bandit`) from finite discrete VoI supports to arbitrary independent
finite-variance probability laws `(μ : ι → Measure ℝ)` over `Measure.pi μ`, proven under
standard Lean axioms.

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section III-B
  (`eq:continuous_reward`), Section V (`alg:semibandit`, Theorem 4 `th:bandit`).
-/

public section

namespace Papers.arxiv_2508_19141

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section MeasurePopulationStatistics

/-- Stationary transmission probability $\rho_m = \mu_m((\theta_m, \infty))$ of node `m`. -/
noncomputable def measNodeTxProb {ι : Type*} (μ : ι → Measure ℝ) (θ : ι → ℝ) (m : ι) : ℝ :=
  (μ m).real (Set.Ioi (θ m))

/-- Definitional equation for `measNodeTxProb`. -/
theorem measNodeTxProb_def {ι : Type*} (μ : ι → Measure ℝ) (θ : ι → ℝ) (m : ι) :
    measNodeTxProb μ θ m = (μ m).real (Set.Ioi (θ m)) := by unfold measNodeTxProb; rfl

/-- Nonnegativity of `measNodeTxProb`. -/
theorem measNodeTxProb_nonneg {ι : Type*} (μ : ι → Measure ℝ) (θ : ι → ℝ) (m : ι) :
    0 ≤ measNodeTxProb μ θ m := by rw [measNodeTxProb_def]; exact measureReal_nonneg

/-- Upper bound `measNodeTxProb ≤ 1` when `μ m` is a probability measure. -/
theorem measNodeTxProb_le_one {ι : Type*} (μ : ι → Measure ℝ) (θ : ι → ℝ) (m : ι)
    [IsProbabilityMeasure (μ m)] : measNodeTxProb μ θ m ≤ 1 := by
  rw [measNodeTxProb_def]; exact measureReal_le_one

/-- Relation between `measNodeTxProb` and the cumulative distribution function `cdf (μ m)`. -/
theorem measNodeTxProb_eq_one_sub_cdf {ι : Type*} (μ : ι → Measure ℝ) (θ : ι → ℝ) (m : ι)
    [IsProbabilityMeasure (μ m)] : measNodeTxProb μ θ m = 1 - cdf (μ m) (θ m) := by
  rw [measNodeTxProb_def, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_def, measure_univ, ENNReal.toReal_one, ProbabilityTheory.cdf_eq_real]

/-- Aggregate network transmission rate $\bar{\rho} = \sum_m \rho_m$. -/
noncomputable def measAggTxRate {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ m : ι, measNodeTxProb μ θ m

/-- Definitional equation for `measAggTxRate`. -/
theorem measAggTxRate_def {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) (θ : ι → ℝ) :
    measAggTxRate μ θ = ∑ m : ι, measNodeTxProb μ θ m := by unfold measAggTxRate; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Silence probability $\zeta_n = \prod_{\ell \neq n} (1 - \rho_\ell)$ of other nodes. -/
noncomputable def measOtherSilenceProb (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  ∏ l ∈ Finset.univ.erase n, (1 - measNodeTxProb μ θ l)

/-- Definitional equation for `measOtherSilenceProb`. -/
theorem measOtherSilenceProb_def (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) :
    measOtherSilenceProb μ θ n = ∏ l ∈ Finset.univ.erase n, (1 - measNodeTxProb μ θ l) := by
  unfold measOtherSilenceProb; rfl

/-- Nonnegativity of `measOtherSilenceProb` for probability measures. -/
theorem measOtherSilenceProb_nonneg (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)]
    (θ : ι → ℝ) (n : ι) : 0 ≤ measOtherSilenceProb μ θ n := by
  rw [measOtherSilenceProb_def]
  exact Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (measNodeTxProb_le_one μ θ l)

/-- Probability $\alpha_n = 1 - \zeta_n$ that at least one node other than `n` transmits. -/
noncomputable def measOtherAnyTxProb (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  1 - measOtherSilenceProb μ θ n

/-- Definitional equation for `measOtherAnyTxProb`. -/
theorem measOtherAnyTxProb_def (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) :
    measOtherAnyTxProb μ θ n = 1 - measOtherSilenceProb μ θ n := by
  unfold measOtherAnyTxProb; rfl

/-- Probability $\beta_n$ that exactly one node other than `n` transmits. -/
noncomputable def measOtherSingleSuccessProb (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.erase n,
    measNodeTxProb μ θ m * ∏ l ∈ (Finset.univ.erase m).erase n, (1 - measNodeTxProb μ θ l)

/-- Definitional equation for `measOtherSingleSuccessProb`. -/
theorem measOtherSingleSuccessProb_def (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) :
    measOtherSingleSuccessProb μ θ n = ∑ m ∈ Finset.univ.erase n, measNodeTxProb μ θ m *
      ∏ l ∈ (Finset.univ.erase m).erase n, (1 - measNodeTxProb μ θ l) := by
  unfold measOtherSingleSuccessProb; rfl

/-- Expected successful opponent VoI $\mu_{-n}$ when node `n` is silent. -/
noncomputable def measOtherSingleSuccessVoI (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.erase n, (∫ v in Set.Ioi (θ m), v ∂(μ m)) *
    ∏ l ∈ (Finset.univ.erase m).erase n, (1 - measNodeTxProb μ θ l)

/-- Definitional equation for `measOtherSingleSuccessVoI`. -/
theorem measOtherSingleSuccessVoI_def (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) :
    measOtherSingleSuccessVoI μ θ n = ∑ m ∈ Finset.univ.erase n,
      (∫ v in Set.Ioi (θ m), v ∂(μ m)) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - measNodeTxProb μ θ l) := by
  unfold measOtherSingleSuccessVoI; rfl

/-- Conditional expected opponent VoI $\lambda_n = \mu_{-n} / \alpha_n$. -/
noncomputable def measOtherCondVoI (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  measOtherSingleSuccessVoI μ θ n / measOtherAnyTxProb μ θ n

/-- Definitional equation for `measOtherCondVoI`. -/
theorem measOtherCondVoI_def (μ : ι → Measure ℝ) (θ : ι → ℝ) (n : ι) :
    measOtherCondVoI μ θ n = measOtherSingleSuccessVoI μ θ n / measOtherAnyTxProb μ θ n := by
  unfold measOtherCondVoI; rfl

/-- Expected push-based GoMA network reward for threshold profile `θ` under `μ`. -/
noncomputable def measThresholdNetworkReward (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ n : ι,
    (measOtherSilenceProb μ θ n * (∫ v in Set.Ioi (θ n), v ∂(μ n)) - ψ * measNodeTxProb μ θ n)

/-- Definitional equation for `measThresholdNetworkReward`. -/
theorem measThresholdNetworkReward_def (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) :
    measThresholdNetworkReward μ ψ θ = ∑ n : ι,
      (measOtherSilenceProb μ θ n * (∫ v in Set.Ioi (θ n), v ∂(μ n)) -
        ψ * measNodeTxProb μ θ n) := by
  unfold measThresholdNetworkReward; rfl

/-- Bridge connecting `measThresholdNetworkReward` in value space to `contExpectedReward` in
quantile space for arbitrary probability laws `μ : ι → Measure ℝ`. -/
theorem measThresholdNetworkReward_eq_contExpectedReward (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (ψ : ℝ) (θ : ι → ℝ) :
    measThresholdNetworkReward μ ψ θ =
      contExpectedReward μ ψ (fun m ↦ contThresholdStrategy (cdf (μ m) (θ m))) := by
  rw [measThresholdNetworkReward_def, contExpectedReward_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have htx : ∀ m, measNodeTxProb μ θ m =
      contExpectedTxProb (contThresholdStrategy (cdf (μ m) (θ m))) := fun m ↦ by
    rw [measNodeTxProb_eq_one_sub_cdf, contExpectedTxProb_contThresholdStrategy_cdf]
  have hsil : measOtherSilenceProb μ θ n =
      contOtherSilenceProb (fun m ↦ contThresholdStrategy (cdf (μ m) (θ m))) n := by
    rw [measOtherSilenceProb_def, contOtherSilenceProb_def]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [htx l]
  rw [hsil, htx n, ← contExpectedReward_quantile_threshold_eq_setIntegral_Ioi (μ n) (θ n)]

/-- Under `[∀ m, NullSingletonClass (μ m)]`, `measThresholdNetworkReward` equals the closed
upper-tail (`Set.Ici`) expected reward. -/
theorem measThresholdNetworkReward_eq_Ici (μ : ι → Measure ℝ)
    [∀ m, NullSingletonClass (μ m)] (ψ : ℝ) (θ : ι → ℝ) :
    measThresholdNetworkReward μ ψ θ = ∑ n : ι,
      (measOtherSilenceProb μ θ n * (∫ v in Set.Ici (θ n), v ∂(μ n)) -
        ψ * (μ n).real (Set.Ici (θ n))) := by
  rw [measThresholdNetworkReward_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, measNodeTxProb_def, measureReal_congr Ioi_ae_eq_Ici]

end MeasurePopulationStatistics

section BernoulliAndAlgebraHelpers

private lemma bernoulli_tail_bounds_aux {α : Type*} [DecidableEq α] {s : Finset α} {ρ : α → ℝ}
    (hρ : ∀ l ∈ s, 0 ≤ ρ l ∧ ρ l ≤ 1) :
    0 ≤ 1 - (∏ l ∈ s, (1 - ρ l)) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) ∧
      (1 - (∏ l ∈ s, (1 - ρ l)) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) = 0 →
        (∑ m ∈ s, ρ m) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) = 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hρs : ∀ l ∈ s, 0 ≤ ρ l ∧ ρ l ≤ 1 := fun l hl ↦ hρ l (Finset.mem_insert_of_mem hl)
    obtain ⟨ih1, ih2⟩ := ih hρs
    have hρa0 : 0 ≤ ρ a := (hρ a (Finset.mem_insert_self a s)).1
    have hB0 : 0 ≤ ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l) :=
      Finset.sum_nonneg fun m hm ↦ mul_nonneg (hρs m hm).1
        (Finset.prod_nonneg fun l hl ↦ sub_nonneg.mpr (hρs l (Finset.mem_of_mem_erase hl)).2)
    have hB_ins : ∑ m ∈ insert a s, ρ m * ∏ l ∈ (insert a s).erase m, (1 - ρ l) =
        ρ a * (∏ l ∈ s, (1 - ρ l)) + (1 - ρ a) * ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hm),
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring
    rw [Finset.prod_insert ha, hB_ins, Finset.sum_insert ha]
    set P := ∏ l ∈ s, (1 - ρ l); set B := ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)
    set R := ∑ m ∈ s, ρ m
    rw [show 1 - ((1 - ρ a) * P) - (ρ a * P + (1 - ρ a) * B) = (1 - P - B) + ρ a * B by ring,
      show (ρ a + R) - (ρ a * P + (1 - ρ a) * B) =
        (R - B) + ρ a * (1 - P - B) + 2 * (ρ a * B) by ring]
    refine ⟨add_nonneg ih1 (mul_nonneg hρa0 hB0), fun h0 ↦ ?_⟩
    have hmul_ab : 0 ≤ ρ a * B := mul_nonneg hρa0 hB0
    have hD0 : 1 - P - B = 0 := by linarith
    have hab0 : ρ a * B = 0 := by linarith
    rw [ih2 hD0, hD0, hab0]; ring

private lemma measOtherAnyTxProb_sub_single_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (θ : ι → ℝ) (n : ι) :
    0 ≤ measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n ∧
      (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n = 0 →
        measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n = 0) := by
  have h := bernoulli_tail_bounds_aux (s := Finset.univ.erase n)
    (ρ := fun l ↦ measNodeTxProb μ θ l) fun l _ ↦
      ⟨measNodeTxProb_nonneg μ θ l, measNodeTxProb_le_one μ θ l⟩
  have hR : measAggTxRate μ θ - measNodeTxProb μ θ n =
      ∑ m ∈ Finset.univ.erase n, measNodeTxProb μ θ m := by
    rw [measAggTxRate_def,
      ← Finset.add_sum_erase Finset.univ (fun m ↦ measNodeTxProb μ θ m) (Finset.mem_univ n)]; ring
  have hB : ∑ m ∈ Finset.univ.erase n, measNodeTxProb μ θ m *
        ∏ l ∈ (Finset.univ.erase n).erase m, (1 - measNodeTxProb μ θ l) =
      measOtherSingleSuccessProb μ θ n := by
    rw [measOtherSingleSuccessProb_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.erase_right_comm]
  rw [measOtherAnyTxProb_def, measOtherSilenceProb_def, hR, ← hB]; exact h

private lemma measOtherAnyTxProb_mul_condVoI_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (θ : ι → ℝ) (n : ι) :
    measOtherAnyTxProb μ θ n * measOtherCondVoI μ θ n = measOtherSingleSuccessVoI μ θ n := by
  by_cases hα : measOtherAnyTxProb μ θ n = 0
  · rw [hα, zero_mul]
    have hζ : measOtherSilenceProb μ θ n = 1 := by rw [measOtherAnyTxProb_def] at hα; linarith
    have hρ_zero : ∀ m ∈ Finset.univ.erase n, measNodeTxProb μ θ m = 0 := by
      by_contra hnot; push Not at hnot; obtain ⟨m₀, hm₀, hm₀_ne⟩ := hnot
      have hm₀_pos : 0 < measNodeTxProb μ θ m₀ :=
        lt_of_le_of_ne (measNodeTxProb_nonneg μ θ m₀) (Ne.symm hm₀_ne)
      have hrem_le : ∏ l ∈ (Finset.univ.erase n).erase m₀, (1 - measNodeTxProb μ θ l) ≤ 1 :=
        (Finset.prod_induction (fun l ↦ 1 - measNodeTxProb μ θ l) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
          ⟨zero_le_one, le_rfl⟩ fun l _ ↦
            ⟨sub_nonneg.mpr (measNodeTxProb_le_one μ θ l),
              sub_le_self _ (measNodeTxProb_nonneg μ θ l)⟩).2
      have hsub_le : measOtherSilenceProb μ θ n ≤ 1 - measNodeTxProb μ θ m₀ := by
        rw [measOtherSilenceProb_def, ← Finset.mul_prod_erase (Finset.univ.erase n) _ hm₀]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (measNodeTxProb_le_one μ θ m₀)) hrem_le
      linarith
    symm; rw [measOtherSingleSuccessVoI_def]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmeas0 : μ m (Set.Ioi (θ m)) = 0 := (measureReal_eq_zero_iff
      (measure_ne_top (μ m) _)).mp (measNodeTxProb_def μ θ m ▸ hρ_zero m hm)
    rw [setIntegral_measure_zero (fun v ↦ v) hmeas0, zero_mul]
  · rw [measOtherCondVoI_def, mul_div_cancel₀ _ hα]

private lemma measOtherAnyTxProb_mul_div_agg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (θ : ι → ℝ) (n : ι) (ψ : ℝ) :
    measOtherAnyTxProb μ θ n *
        (ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) / measOtherAnyTxProb μ θ n) =
      ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) := by
  by_cases hα : measOtherAnyTxProb μ θ n = 0
  · rw [hα, zero_mul]
    have hβ0 : 0 ≤ measOtherSingleSuccessProb μ θ n := by
      rw [measOtherSingleSuccessProb_def]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (measNodeTxProb_nonneg μ θ m)
        (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (measNodeTxProb_le_one μ θ l))
    obtain ⟨h1, h2⟩ := measOtherAnyTxProb_sub_single_bounds μ θ n
    have hE0 := h2 (by linarith)
    rw [show measAggTxRate μ θ - measNodeTxProb μ θ n = 0 by linarith, mul_zero]
  · exact mul_div_cancel₀ _ hα

private lemma measCollProb_mul_div_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)] (θ : ι → ℝ) (n : ι) (ψ : ℝ) :
    (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n) *
        (ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) /
          (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n)) =
      ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) := by
  by_cases hD : measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n = 0
  · rw [hD, zero_mul, (measOtherAnyTxProb_sub_single_bounds μ θ n).2 hD, mul_zero]
  · exact mul_div_cancel₀ _ hD

end BernoulliAndAlgebraHelpers

section ChannelFeedback

variable {ι : Type*} [Fintype ι]

/-- Set of nodes transmitting under threshold profile `θ` when realized VoI is `v`. -/
noncomputable def channelTxNodes (θ : ι → ℝ) (v : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun k ↦ θ k < v k

/-- Definitional equation for `channelTxNodes`. -/
theorem channelTxNodes_def (θ : ι → ℝ) (v : ι → ℝ) :
    channelTxNodes θ v = Finset.univ.filter fun k ↦ θ k < v k := by unfold channelTxNodes; rfl

/-- Observable slot feedback generated by realized VoI profile `v : ι → ℝ`. -/
noncomputable def channelOutcome (θ : ι → ℝ) (v : ι → ℝ) : SlotOutcome :=
  if (channelTxNodes θ v).card = 0 then SlotOutcome.silence
  else if (channelTxNodes θ v).card = 1 then SlotOutcome.success
  else SlotOutcome.collision

/-- Definitional equation for `channelOutcome`. -/
theorem channelOutcome_def (θ : ι → ℝ) (v : ι → ℝ) :
    channelOutcome θ v =
      if (channelTxNodes θ v).card = 0 then SlotOutcome.silence
      else if (channelTxNodes θ v).card = 1 then SlotOutcome.success
      else SlotOutcome.collision := by unfold channelOutcome; rfl

/-- Observable received VoI `v_rx` broadcast on `success` (`v m` for unique transmitter `m`). -/
noncomputable def channelRxVoI (θ : ι → ℝ) (v : ι → ℝ) : ℝ :=
  if (channelTxNodes θ v).card = 1 then ∑ m ∈ channelTxNodes θ v, v m else 0

/-- Definitional equation for `channelRxVoI`. -/
theorem channelRxVoI_def (θ : ι → ℝ) (v : ι → ℝ) :
    channelRxVoI θ v =
      if (channelTxNodes θ v).card = 1 then ∑ m ∈ channelTxNodes θ v, v m else 0 := by
  unfold channelRxVoI; rfl

/-- Characterization of a silent slot under `channelOutcome`. -/
@[simp]
theorem channelOutcome_eq_silence_iff (θ : ι → ℝ) (v : ι → ℝ) :
    channelOutcome θ v = SlotOutcome.silence ↔ ∀ m, v m ≤ θ m := by
  rw [channelOutcome_def]
  have h0 : (channelTxNodes θ v).card = 0 ↔ ∀ m, v m ≤ θ m := by
    simp [Finset.card_eq_zero, channelTxNodes_def, Finset.filter_eq_empty_iff]
  split_ifs with h1 _
  · exact iff_of_true rfl (h0.mp h1)
  · exact iff_of_false (by decide) fun h ↦ h1 (h0.mpr h)
  · exact iff_of_false (by decide) fun h ↦ h1 (h0.mpr h)

/-- Characterization of a successful slot under `channelOutcome`. -/
@[simp]
theorem channelOutcome_eq_success_iff (θ : ι → ℝ) (v : ι → ℝ) :
    channelOutcome θ v = SlotOutcome.success ↔ ∃ m, channelTxNodes θ v = {m} := by
  rw [channelOutcome_def, ← Finset.card_eq_one]
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (by omega)
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

/-- Evaluation of `channelRxVoI` when a unique node `m` transmits. -/
theorem channelRxVoI_eq_of_eq_singleton {θ : ι → ℝ} {v : ι → ℝ} {m : ι}
    (hm : channelTxNodes θ v = {m}) : channelRxVoI θ v = v m := by
  rw [channelRxVoI_def, hm]; simp only [Finset.card_singleton, ↓reduceIte, Finset.sum_singleton]

end ChannelFeedback

section ChannelEstimatorAndTheorem4

/-- Concrete semi-bandit estimator (Algorithm 2) evaluated on realized VoI profile `v : ι → ℝ`. -/
noncomputable def semiBanditProfileEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) (v : ι → ℝ) : ℝ :=
  semiBanditEstimate ψ (θ n) (channelOutcome θ v) (v n) (channelRxVoI θ v)
    (measAggTxRate μ θ) (measNodeTxProb μ θ n) (measOtherAnyTxProb μ θ n)
    (measOtherSingleSuccessProb μ θ n) (measOtherCondVoI μ θ n) θ_cand

/-- Definitional equation for `semiBanditProfileEstimate`. -/
theorem semiBanditProfileEstimate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) (v : ι → ℝ) :
    semiBanditProfileEstimate μ ψ θ n θ_cand v =
      semiBanditEstimate ψ (θ n) (channelOutcome θ v) (v n) (channelRxVoI θ v)
        (measAggTxRate μ θ) (measNodeTxProb μ θ n) (measOtherAnyTxProb μ θ n)
        (measOtherSingleSuccessProb μ θ n) (measOtherCondVoI μ θ n) θ_cand := by
  unfold semiBanditProfileEstimate; rfl

private noncomputable def indLe (c x : ℝ) : ℝ := if x ≤ c then 1 else 0

private lemma indLe_eq_one_sub_thresholdStrategy (c x : ℝ) :
    indLe c x = 1 - thresholdStrategy c x := by
  by_cases h : x ≤ c
  · simp [indLe, h]
  · simp [indLe, h, thresholdStrategy_of_lt (not_le.mp h)]

private lemma measurable_indLe (c : ℝ) : Measurable (indLe c) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma measurable_thresholdStrategy_real (c : ℝ) : Measurable (thresholdStrategy c) := by
  have h : thresholdStrategy c = fun x ↦ if c < x then 1 else 0 := by
    funext x; rw [thresholdStrategy_def]
  rw [h]; exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma thresholdStrategy_eq_indicator (c : ℝ) :
    thresholdStrategy c = (Set.Ioi c).indicator (1 : ℝ → ℝ) := by
  funext x; by_cases h : c < x
  · simp [thresholdStrategy_of_lt h, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
  · simp [thresholdStrategy_of_le (not_lt.mp h),
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp h))]

private lemma thresholdStrategy_mul_eq_indicator (c : ℝ) :
    (fun x : ℝ ↦ thresholdStrategy c x * x) = (Set.Ioi c).indicator id := by
  funext x; by_cases h : c < x
  · simp [thresholdStrategy_of_lt h, Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
  · simp [thresholdStrategy_of_le (not_lt.mp h),
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp h))]

private lemma integrable_of_abs_le_const {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

private lemma integrable_indLe (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    Integrable (indLe c) ν := integrable_of_abs_le_const (measurable_indLe c) 1 fun x ↦ by
  dsimp only [indLe]; split_ifs <;> norm_num

private lemma integrable_thresholdStrategy_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : ℝ) : Integrable (thresholdStrategy c) ν :=
  integrable_of_abs_le_const (measurable_thresholdStrategy_real c) 1 fun x ↦ by
    rw [thresholdStrategy_def]; split_ifs <;> norm_num

private lemma integral_thresholdStrategy_eq (ν : Measure ℝ) (c : ℝ) :
    ∫ x, thresholdStrategy c x ∂ν = ν.real (Set.Ioi c) := by
  rw [thresholdStrategy_eq_indicator, integral_indicator_one measurableSet_Ioi]

private lemma integral_indLe_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    ∫ x, indLe c x ∂ν = 1 - ν.real (Set.Ioi c) := by
  have heq : indLe c = fun x ↦ 1 - thresholdStrategy c x :=
    funext (indLe_eq_one_sub_thresholdStrategy c)
  rw [heq, integral_sub (integrable_const 1) (integrable_thresholdStrategy_real ν c),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_thresholdStrategy_eq]

private lemma integral_thresholdStrategy_mul_id_eq {ν : Measure ℝ} (c : ℝ) :
    ∫ x, thresholdStrategy c x * x ∂ν = ∫ x in Set.Ioi c, x ∂ν := by
  rw [thresholdStrategy_mul_eq_indicator, integral_indicator measurableSet_Ioi]; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def estCollTx (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι)
    (θ_cand y : ℝ) : ℝ :=
  thresholdStrategy (θ n) y *
    ((1 - thresholdStrategy θ_cand y) * measOtherCondVoI μ θ n -
      ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) / measOtherAnyTxProb μ θ n -
      ψ * thresholdStrategy θ_cand y)

private noncomputable def estCollSilent (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι)
    (θ_cand y : ℝ) : ℝ :=
  indLe (θ n) y *
    (-(ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) /
        (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n)) -
      ψ * thresholdStrategy θ_cand y)

private noncomputable def prodOne (n : ι) (g : ℝ → ℝ) (h : ι → ℝ → ℝ) (v : ι → ℝ) : ℝ :=
  ∏ i : ι, (if i = n then g (v i) else h i (v i))

private noncomputable def prodTwo (n m : ι) (gn gm : ℝ → ℝ) (h : ι → ℝ → ℝ)
    (v : ι → ℝ) : ℝ :=
  ∏ i : ι, (if i = n then gn (v i) else if i = m then gm (v i) else h i (v i))

private lemma prodOne_eval (n : ι) (g : ℝ → ℝ) (h : ι → ℝ → ℝ) (v : ι → ℝ) :
    prodOne n g h v = g (v n) * ∏ l ∈ Finset.univ.erase n, h l (v l) := by
  rw [prodOne, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ite_eq_left_iff.mpr (by simp)]
  exact congrArg _ (Finset.prod_congr rfl fun l hl ↦
    by rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.ne_of_mem_erase hl)])

private lemma prodTwo_eval {n m : ι} (hmn : m ≠ n) (gn gm : ℝ → ℝ) (h : ι → ℝ → ℝ)
    (v : ι → ℝ) :
    prodTwo n m gn gm h v =
      gn (v n) * (gm (v m) * ∏ l ∈ (Finset.univ.erase m).erase n, h l (v l)) := by
  rw [prodTwo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ite_eq_left_iff.mpr (by simp)]
  congr 1
  rw [← Finset.mul_prod_erase (Finset.univ.erase n) _
      (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩),
    ite_eq_right_iff.mpr (fun heq ↦ absurd heq hmn), ite_eq_left_iff.mpr (by simp),
    Finset.erase_right_comm]
  congr 1; refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hln : l ≠ n := Finset.ne_of_mem_erase hl
  have hlm : l ≠ m := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
  rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hln),
    ite_eq_right_iff.mpr (fun heq ↦ absurd heq hlm)]

private lemma measurable_prodOne (n : ι) {g : ℝ → ℝ} {h : ι → ℝ → ℝ}
    (hg : Measurable g) (hh : ∀ i, Measurable (h i)) : Measurable (prodOne n g h) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ by
    split_ifs <;> [exact hg.comp (measurable_pi_apply i); exact (hh i).comp (measurable_pi_apply i)]

private lemma measurable_prodTwo (n m : ι) {gn gm : ℝ → ℝ} {h : ι → ℝ → ℝ}
    (hgn : Measurable gn) (hgm : Measurable gm) (hh : ∀ i, Measurable (h i)) :
    Measurable (prodTwo n m gn gm h) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ by
    split_ifs <;> [exact hgn.comp (measurable_pi_apply i);
      exact hgm.comp (measurable_pi_apply i); exact (hh i).comp (measurable_pi_apply i)]

private lemma integrable_prodOne (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (n : ι)
    {g : ℝ → ℝ} {h : ι → ℝ → ℝ} (hg : Integrable g (μ n))
    (hh : ∀ i, i ≠ n → Integrable (h i) (μ i)) : Integrable (prodOne n g h) (Measure.pi μ) := by
  let f : ι → ℝ → ℝ := fun i x ↦ if i = n then g x else h i x
  change Integrable (fun v : ι → ℝ ↦ ∏ i : ι, f i (v i)) (Measure.pi μ)
  exact Integrable.fintype_prod fun i ↦ by
    by_cases hi : i = n <;> [subst hi; skip] <;> simp [f, *]

private lemma integrable_prodTwo (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] {n m : ι}
    (hmn : m ≠ n) {gn gm : ℝ → ℝ} {h : ι → ℝ → ℝ}
    (hgn : Integrable gn (μ n)) (hgm : Integrable gm (μ m))
    (hh : ∀ i, i ≠ n → i ≠ m → Integrable (h i) (μ i)) :
    Integrable (prodTwo n m gn gm h) (Measure.pi μ) := by
  let f : ι → ℝ → ℝ := fun i x ↦ if i = n then gn x else if i = m then gm x else h i x
  change Integrable (fun v : ι → ℝ ↦ ∏ i : ι, f i (v i)) (Measure.pi μ)
  exact Integrable.fintype_prod fun i ↦ by
    by_cases h1 : i = n
    · subst h1; simp [f, hgn]
    · by_cases h2 : i = m
      · subst h2; simp [f, hmn, hgm]
      · simp [f, h1, h2, hh i h1 h2]

private lemma integral_prodOne (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (n : ι)
    (g : ℝ → ℝ) (h : ι → ℝ → ℝ) :
    ∫ v, prodOne n g h v ∂(Measure.pi μ) =
      (∫ y, g y ∂(μ n)) * ∏ l ∈ Finset.univ.erase n, ∫ x, h l x ∂(μ l) := by
  let f : ι → ℝ → ℝ := fun i x ↦ if i = n then g x else h i x
  change (∫ v, ∏ i : ι, f i (v i) ∂(Measure.pi μ)) = _
  rw [integral_fintype_prod_eq_prod f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  simp only [f, ↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl])

private lemma integral_prodTwo (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] {n m : ι}
    (hmn : m ≠ n) (gn gm : ℝ → ℝ) (h : ι → ℝ → ℝ) :
    ∫ v, prodTwo n m gn gm h v ∂(Measure.pi μ) = (∫ y, gn y ∂(μ n)) *
      ((∫ u, gm u ∂(μ m)) * ∏ l ∈ (Finset.univ.erase m).erase n, ∫ x, h l x ∂(μ l)) := by
  let f : ι → ℝ → ℝ := fun i x ↦ if i = n then gn x else if i = m then gm x else h i x
  change (∫ v, ∏ i : ι, f i (v i) ∂(Measure.pi μ)) = _
  rw [integral_fintype_prod_eq_prod f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  simp only [f, ↓reduceIte]; congr 1
  rw [← Finset.mul_prod_erase (Finset.univ.erase n) _
      (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ m⟩),
    Finset.erase_right_comm]
  simp only [hmn, ↓reduceIte]; congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hln : l ≠ n := Finset.ne_of_mem_erase hl
  have hlm : l ≠ m := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
  simp only [hln, hlm, ↓reduceIte]

private lemma semiBanditProfileEstimate_eq_decomp (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ)
    (n : ι) (θ_cand : ℝ) (v : ι → ℝ) :
    semiBanditProfileEstimate μ ψ θ n θ_cand v =
      prodOne n (fun y ↦ thresholdStrategy θ_cand y * (y - ψ)) (fun i ↦ indLe (θ i)) v +
      prodOne n (estCollTx μ ψ θ n θ_cand) (fun _ _ ↦ 1) v -
      prodOne n (estCollTx μ ψ θ n θ_cand) (fun i ↦ indLe (θ i)) v +
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (fun y ↦ indLe (θ n) y * (1 - thresholdStrategy θ_cand y))
          (fun y ↦ thresholdStrategy (θ m) y * y) (fun i ↦ indLe (θ i)) v) -
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (fun y ↦ indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ)
          (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i)) v) +
      prodOne n (estCollSilent μ ψ θ n θ_cand) (fun _ _ ↦ 1) v -
      prodOne n (estCollSilent μ ψ θ n θ_cand) (fun i ↦ indLe (θ i)) v -
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (estCollSilent μ ψ θ n θ_cand)
          (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i)) v) := by
  simp_rw [prodOne_eval, Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl fun m hm ↦ prodTwo_eval (Finset.ne_of_mem_erase hm) _ _ _ v,
    Finset.sum_congr rfl fun m hm ↦ prodTwo_eval (Finset.ne_of_mem_erase hm) _ _ _ v,
    Finset.sum_congr rfl fun m hm ↦ prodTwo_eval (Finset.ne_of_mem_erase hm) _ _ _ v]
  let otherTx : Finset ι := (Finset.univ.erase n).filter fun k ↦ θ k < v k
  have htx_split : channelTxNodes θ v = if θ n < v n then insert n otherTx else otherTx := by
    ext k; simp only [channelTxNodes_def, otherTx, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkn : k = n <;> [subst hkn; skip] <;> split_ifs <;> simp [*, Finset.mem_erase]
  have hn_not_mem : n ∉ otherTx := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  rcases Nat.lt_trichotomy otherTx.card 1 with h0 | h1 | hge2
  · have hemp : otherTx = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall : ∀ l ∈ Finset.univ.erase n, v l ≤ θ l := fun l hl ↦ by
      by_contra hlt; exact hemp ▸ Finset.mem_filter.mpr ⟨hl, not_le.mp hlt⟩ |> Finset.notMem_empty l
    have hZ1 : (∏ l ∈ Finset.univ.erase n, indLe (θ l) (v l)) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by simp [indLe, hall l hl]
    have hT0 : ∀ m ∈ Finset.univ.erase n, thresholdStrategy (θ m) (v m) = 0 := fun m hm ↦
      thresholdStrategy_of_le (hall m hm)
    rw [hZ1, Finset.sum_eq_zero fun m hm ↦ by simp [hT0 m hm],
      Finset.sum_eq_zero fun m hm ↦ by simp [hT0 m hm],
      Finset.sum_eq_zero fun m hm ↦ by simp [hT0 m hm],
      semiBanditProfileEstimate_def, channelOutcome_def, htx_split, hemp]
    by_cases hn : θ n < v n
    · have hcard1 : (insert n (∅ : Finset ι)).card = 1 := Finset.card_singleton n
      simp only [hn, ↓reduceIte, hcard1, show (1 : ℕ) ≠ 0 by decide, semiBanditEstimate_success]
      ring
    · simp only [hn, ↓reduceIte, Finset.card_empty, semiBanditEstimate_silence]; ring
  · obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp h1
    have hm₀_in : m₀ ∈ otherTx := by rw [hm₀]; exact Finset.mem_singleton_self m₀
    have hm₀_mem : m₀ ∈ Finset.univ.erase n := (Finset.mem_filter.mp hm₀_in).1
    have hm₀_gt : θ m₀ < v m₀ := (Finset.mem_filter.mp hm₀_in).2
    have hm₀_ne : m₀ ≠ n := Finset.ne_of_mem_erase hm₀_mem
    have hZ0 : (∏ l ∈ Finset.univ.erase n, indLe (θ l) (v l)) = 0 :=
      Finset.prod_eq_zero hm₀_mem (by simp [indLe, not_le.mpr hm₀_gt])
    have hP_m₀ : (∏ l ∈ (Finset.univ.erase m₀).erase n, indLe (θ l) (v l)) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hln : l ≠ n := Finset.ne_of_mem_erase hl
      have hlm : l ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
      have hle : v l ≤ θ l := by
        by_contra hlt
        have hl_in : l ∈ otherTx :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hln, Finset.mem_univ l⟩, not_le.mp hlt⟩
        rw [hm₀] at hl_in; exact hlm (Finset.mem_singleton.mp hl_in)
      simp [indLe, hle]
    have hT_ne : ∀ m ∈ Finset.univ.erase n, m ≠ m₀ → thresholdStrategy (θ m) (v m) = 0 :=
      fun m hm hne ↦ thresholdStrategy_of_le (by
        by_contra hlt
        have hm_in : m ∈ otherTx := Finset.mem_filter.mpr ⟨hm, not_le.mp hlt⟩
        rw [hm₀] at hm_in; exact hne (Finset.mem_singleton.mp hm_in))
    rw [hZ0, Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [hT_ne m hm hne])
        (fun h ↦ absurd hm₀_mem h),
      Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [hT_ne m hm hne])
        (fun h ↦ absurd hm₀_mem h),
      Finset.sum_eq_single m₀ (fun m hm hne ↦ by simp [hT_ne m hm hne])
        (fun h ↦ absurd hm₀_mem h),
      thresholdStrategy_of_lt hm₀_gt, hP_m₀, semiBanditProfileEstimate_def, channelOutcome_def,
      channelRxVoI_def, htx_split, hm₀]
    by_cases hn : θ n < v n
    · have hcard2 : (insert n ({m₀} : Finset ι)).card = 2 := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hm₀_ne.symm),
          Finset.card_singleton]
      simp only [hn, ↓reduceIte, hcard2, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, semiBanditEstimate_collision]
      have hle_ind : indLe (θ n) (v n) = 0 := by simp [indLe, not_le.mpr hn]
      simp only [estCollTx, estCollSilent, thresholdStrategy_of_lt hn, hle_ind]; ring
    · have hle_ind : indLe (θ n) (v n) = 1 := by simp [indLe, not_lt.mp hn]
      simp only [hn, ↓reduceIte, Finset.card_singleton, show (1 : ℕ) ≠ 0 by decide,
        Finset.sum_singleton, semiBanditEstimate_success]
      simp only [estCollTx, estCollSilent, thresholdStrategy_of_le (not_lt.mp hn), hle_ind]; ring
  · obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < otherTx.card)
    have hZ0 : (∏ l ∈ Finset.univ.erase n, indLe (θ l) (v l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mp hl₀).1
        (by simp [indLe, not_le.mpr (Finset.mem_filter.mp hl₀).2])
    have hT0 : ∀ m ∈ Finset.univ.erase n,
        thresholdStrategy (θ m) (v m) *
          ∏ l ∈ (Finset.univ.erase m).erase n, indLe (θ l) (v l) = 0 := fun m hm ↦ by
      by_cases hmm : m ∈ otherTx
      · obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hmm]; omega : 0 < (otherTx.erase m).card)
        have hl₁_tx := (Finset.mem_erase.mp hl₁).2
        have hl₁_mem : l₁ ∈ (Finset.univ.erase m).erase n := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hl₁_tx).1).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl₁).1, Finset.mem_univ l₁⟩⟩
        rw [Finset.prod_eq_zero hl₁_mem
            (by simp [indLe, not_le.mpr (Finset.mem_filter.mp hl₁_tx).2]), mul_zero]
      · rw [thresholdStrategy_of_le (by by_contra hlt; exact hmm (Finset.mem_filter.mpr
          ⟨hm, not_le.mp hlt⟩)), zero_mul]
    have hTv0 : ∀ m ∈ Finset.univ.erase n,
        thresholdStrategy (θ m) (v m) * v m *
          ∏ l ∈ (Finset.univ.erase m).erase n, indLe (θ l) (v l) = 0 :=
      fun m hm ↦ by rw [mul_right_comm, hT0 m hm, zero_mul]
    rw [hZ0, Finset.sum_eq_zero fun m hm ↦ by rw [hTv0 m hm, mul_zero],
      Finset.sum_eq_zero fun m hm ↦ by rw [hT0 m hm, mul_zero],
      Finset.sum_eq_zero fun m hm ↦ by rw [hT0 m hm, mul_zero],
      semiBanditProfileEstimate_def, channelOutcome_def, htx_split]
    by_cases hn : θ n < v n
    · have hcard : (insert n otherTx).card ≠ 0 ∧ (insert n otherTx).card ≠ 1 := by
        rw [Finset.card_insert_of_notMem hn_not_mem]; omega
      simp only [hn, ↓reduceIte, hcard.1, hcard.2, semiBanditEstimate_collision]
      have hle_ind : indLe (θ n) (v n) = 0 := by simp [indLe, not_le.mpr hn]
      simp only [estCollTx, estCollSilent, thresholdStrategy_of_lt hn, hle_ind]; ring
    · have hcard : otherTx.card ≠ 0 ∧ otherTx.card ≠ 1 := ⟨by omega, by omega⟩
      simp only [hn, ↓reduceIte, hcard.1, hcard.2, semiBanditEstimate_collision]
      have hle_ind : indLe (θ n) (v n) = 1 := by simp [indLe, not_lt.mp hn]
      simp only [estCollTx, estCollSilent, thresholdStrategy_of_le (not_lt.mp hn), hle_ind]; ring

private lemma measurable_estCollTx (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι)
    (θ_cand : ℝ) : Measurable (estCollTx μ ψ θ n θ_cand) :=
  (measurable_thresholdStrategy_real (θ n)).mul
    ((((measurable_const.sub (measurable_thresholdStrategy_real θ_cand)).mul measurable_const).sub
      measurable_const).sub (measurable_const.mul (measurable_thresholdStrategy_real θ_cand)))

private lemma measurable_estCollSilent (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ) (n : ι)
    (θ_cand : ℝ) : Measurable (estCollSilent μ ψ θ n θ_cand) :=
  (measurable_indLe (θ n)).mul
    (measurable_const.sub (measurable_const.mul (measurable_thresholdStrategy_real θ_cand)))

/-- **Theorem 4 (`th:bandit`), measurability**: `semiBanditProfileEstimate` is measurable. -/
theorem measurable_semiBanditProfileEstimate (μ : ι → Measure ℝ) (ψ : ℝ) (θ : ι → ℝ)
    (n : ι) (θ_cand : ℝ) : Measurable (semiBanditProfileEstimate μ ψ θ n θ_cand) := by
  have heq : semiBanditProfileEstimate μ ψ θ n θ_cand = fun v ↦
      prodOne n (fun y ↦ thresholdStrategy θ_cand y * (y - ψ)) (fun i ↦ indLe (θ i)) v +
      prodOne n (estCollTx μ ψ θ n θ_cand) (fun _ _ ↦ 1) v -
      prodOne n (estCollTx μ ψ θ n θ_cand) (fun i ↦ indLe (θ i)) v +
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (fun y ↦ indLe (θ n) y * (1 - thresholdStrategy θ_cand y))
          (fun y ↦ thresholdStrategy (θ m) y * y) (fun i ↦ indLe (θ i)) v) -
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (fun y ↦ indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ)
          (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i)) v) +
      prodOne n (estCollSilent μ ψ θ n θ_cand) (fun _ _ ↦ 1) v -
      prodOne n (estCollSilent μ ψ θ n θ_cand) (fun i ↦ indLe (θ i)) v -
      (∑ m ∈ Finset.univ.erase n,
        prodTwo n m (estCollSilent μ ψ θ n θ_cand)
          (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i)) v) :=
    funext (semiBanditProfileEstimate_eq_decomp μ ψ θ n θ_cand)
  rw [heq]
  have ht := measurable_thresholdStrategy_real; have hi := measurable_indLe
  have hc1 := measurable_estCollTx μ ψ θ n θ_cand
  have hc2 := measurable_estCollSilent μ ψ θ n θ_cand
  exact (((((((measurable_prodOne n ((ht θ_cand).mul (measurable_id.sub measurable_const))
      (fun i ↦ hi (θ i))).add (measurable_prodOne n hc1 fun _ ↦ measurable_const)).sub
    (measurable_prodOne n hc1 fun i ↦ hi (θ i))).add
    (Finset.measurable_sum _ fun m _ ↦ measurable_prodTwo n m
      ((hi (θ n)).mul (measurable_const.sub (ht θ_cand))) ((ht (θ m)).mul measurable_id)
      fun i ↦ hi (θ i))).sub
    (Finset.measurable_sum _ fun m _ ↦ measurable_prodTwo n m
      (((hi (θ n)).mul (measurable_const.add (ht θ_cand))).mul measurable_const) (ht (θ m))
      fun i ↦ hi (θ i))).add
    (measurable_prodOne n hc2 fun _ ↦ measurable_const)).sub
    (measurable_prodOne n hc2 fun i ↦ hi (θ i))).sub
    (Finset.measurable_sum _ fun m _ ↦ measurable_prodTwo n m hc2 (ht (θ m)) fun i ↦ hi (θ i))

/-- **Theorem 4 (`th:bandit`), finite second moment ($L^2$)**: `semiBanditProfileEstimate`
belongs to $L^2(\bigotimes_m \mu_m)$ whenever every marginal `μ m` has finite variance. -/
theorem memLp_two_semiBanditProfileEstimate (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ : ∀ m, MemLp id 2 (μ m))
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    MemLp (semiBanditProfileEstimate μ ψ θ n θ_cand) 2 (Measure.pi μ) := by
  set lam := measOtherCondVoI μ θ n; set ρBar := measAggTxRate μ θ
  set ρn := measNodeTxProb μ θ n; set α := measOtherAnyTxProb μ θ n
  set β := measOtherSingleSuccessProb μ θ n
  set C : ℝ :=
    |lam| + 2 * |ψ| + |ψ * (ρBar - ρn) / α| + |ψ * (ρBar - ρn - β) / (α - β)|
  have hg_memLp : MemLp (fun v : ι → ℝ ↦ C + ∑ m : ι, |v m|) 2 (Measure.pi μ) :=
    (memLp_const C).add (memLp_finsetSum Finset.univ fun m _ ↦
      ((hμ m).comp_measurePreserving (measurePreserving_eval μ m)).abs)
  refine hg_memLp.mono'
    (measurable_semiBanditProfileEstimate μ ψ θ n θ_cand).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, semiBanditProfileEstimate_def]
  set a := thresholdStrategy θ_cand (v n)
  have ha0 : 0 ≤ a := by dsimp only [a]; rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have ha1 : a ≤ 1 := by dsimp only [a]; rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have hvn_le : |v n| ≤ ∑ m : ι, |v m| :=
    Finset.single_le_sum (fun m _ ↦ abs_nonneg (v m)) (Finset.mem_univ n)
  have hvrx_le : |channelRxVoI θ v| ≤ ∑ m : ι, |v m| := by
    rw [channelRxVoI_def]; split_ifs
    · exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ abs_nonneg (v m))
    · rw [abs_zero]; exact Finset.sum_nonneg fun m _ ↦ abs_nonneg (v m)
  have hc0 : 0 ≤ |lam| + |ψ * (ρBar - ρn) / α| + |ψ * (ρBar - ρn - β) / (α - β)| + |ψ| := by
    positivity
  have hself : a * |v n - ψ| ≤ C + ∑ m : ι, |v m| := by
    have h1 := mul_le_mul ha1 ((abs_sub (v n) ψ).trans le_rfl) (abs_nonneg _) zero_le_one
    rw [one_mul] at h1; dsimp only [C]; linarith
  cases hω : channelOutcome θ v with
  | silence => rw [semiBanditEstimate_silence, abs_mul, abs_of_nonneg ha0]; exact hself
  | success =>
    rw [semiBanditEstimate_success]; split_ifs
    · rw [abs_mul, abs_of_nonneg ha0]; exact hself
    · change |(1 - a) * channelRxVoI θ v - (1 + a) * ψ| ≤ C + ∑ m : ι, |v m|
      have htri : |(1 - a) * channelRxVoI θ v - (1 + a) * ψ| ≤
          (1 - a) * |channelRxVoI θ v| + (1 + a) * |ψ| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr ha1), abs_of_nonneg (show 0 ≤ 1 + a by linarith)])
      have h1 := mul_le_mul (show 1 - a ≤ 1 by linarith) hvrx_le (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_right (show 1 + a ≤ 2 by linarith) (abs_nonneg ψ)
      rw [one_mul] at h1; dsimp only [C]
      linarith [abs_nonneg lam, abs_nonneg (ψ * (ρBar - ρn) / α),
        abs_nonneg (ψ * (ρBar - ρn - β) / (α - β))]
  | collision =>
    rw [semiBanditEstimate_collision]
    have hsum0 : 0 ≤ ∑ m : ι, |v m| := Finset.sum_nonneg fun m _ ↦ abs_nonneg (v m)
    split_ifs
    · change |(1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a| ≤ C + ∑ m : ι, |v m|
      have htri : |(1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a| ≤
          (1 - a) * |lam| + |ψ * (ρBar - ρn) / α| + |ψ| * a :=
        ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq (by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1), abs_mul, abs_of_nonneg ha0])
      have h1 := mul_le_of_le_one_left (abs_nonneg lam) (by linarith : 1 - a ≤ 1)
      have h2 := mul_le_of_le_one_right (abs_nonneg ψ) ha1
      dsimp only [C]
      linarith [abs_nonneg ψ, abs_nonneg (ψ * (ρBar - ρn - β) / (α - β))]
    · change |-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a| ≤ C + ∑ m : ι, |v m|
      have htri : |-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a| ≤
          |ψ * (ρBar - ρn - β) / (α - β)| + |ψ| * a :=
        (abs_sub _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg ha0])
      have h2 := mul_le_of_le_one_right (abs_nonneg ψ) ha1
      dsimp only [C]
      linarith [abs_nonneg lam, abs_nonneg ψ, abs_nonneg (ψ * (ρBar - ρn) / α)]

/-- **Theorem 4 (`th:bandit`), finite variance**: `evariance` is strictly finite (`< ⊤`). -/
theorem evariance_lt_top_semiBanditProfileEstimate (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ : ∀ m, MemLp id 2 (μ m))
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    ProbabilityTheory.evariance (semiBanditProfileEstimate μ ψ θ n θ_cand) (Measure.pi μ) < ⊤ :=
  ProbabilityTheory.evariance_lt_top (memLp_two_semiBanditProfileEstimate μ hμ ψ θ n θ_cand)

/-- Integrability of `semiBanditProfileEstimate` under finite-variance independent VoI laws. -/
theorem integrable_semiBanditProfileEstimate (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ : ∀ m, MemLp id 2 (μ m))
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    Integrable (semiBanditProfileEstimate μ ψ θ n θ_cand) (Measure.pi μ) :=
  (memLp_two_semiBanditProfileEstimate μ hμ ψ θ n θ_cand).integrable one_le_two

private lemma integrable_estCollTx (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)]
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    Integrable (estCollTx μ ψ θ n θ_cand) (μ n) := by
  refine integrable_of_abs_le_const (measurable_estCollTx μ ψ θ n θ_cand)
    (|measOtherCondVoI μ θ n| +
      |ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) / measOtherAnyTxProb μ θ n| + |ψ|)
    fun y ↦ ?_
  dsimp only [estCollTx]
  have ht0 : 0 ≤ thresholdStrategy (θ n) y := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have ht1 : thresholdStrategy (θ n) y ≤ 1 := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have ha0 : 0 ≤ thresholdStrategy θ_cand y := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have ha1 : thresholdStrategy θ_cand y ≤ 1 := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg ht0]
  have htri : |(1 - thresholdStrategy θ_cand y) * measOtherCondVoI μ θ n -
        ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) / measOtherAnyTxProb μ θ n -
        ψ * thresholdStrategy θ_cand y| ≤
      (1 - thresholdStrategy θ_cand y) * |measOtherCondVoI μ θ n| +
        |ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n) / measOtherAnyTxProb μ θ n| +
        |ψ| * thresholdStrategy θ_cand y :=
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq (by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1), abs_mul, abs_of_nonneg ha0])
  have h1 := mul_le_of_le_one_left (abs_nonneg (measOtherCondVoI μ θ n))
    (by linarith [ha0] : 1 - thresholdStrategy θ_cand y ≤ 1)
  have h2 := mul_le_of_le_one_right (abs_nonneg ψ) ha1
  simpa only [one_mul] using mul_le_mul ht1 (by linarith : |_ - _| ≤ _) (abs_nonneg _) zero_le_one

private lemma integrable_estCollSilent (μ : ι → Measure ℝ) [∀ m, IsProbabilityMeasure (μ m)]
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    Integrable (estCollSilent μ ψ θ n θ_cand) (μ n) := by
  refine integrable_of_abs_le_const (measurable_estCollSilent μ ψ θ n θ_cand)
    (|ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) /
      (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n)| + |ψ|) fun y ↦ ?_
  dsimp only [estCollSilent]
  have ht0 : 0 ≤ indLe (θ n) y := by dsimp only [indLe]; split_ifs <;> norm_num
  have ht1 : indLe (θ n) y ≤ 1 := by dsimp only [indLe]; split_ifs <;> norm_num
  have ha0 : 0 ≤ thresholdStrategy θ_cand y := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have ha1 : thresholdStrategy θ_cand y ≤ 1 := by rw [thresholdStrategy_def]; split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg ht0]
  have htri : |-(ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) /
        (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n)) -
        ψ * thresholdStrategy θ_cand y| ≤
      |ψ * (measAggTxRate μ θ - measNodeTxProb μ θ n - measOtherSingleSuccessProb μ θ n) /
        (measOtherAnyTxProb μ θ n - measOtherSingleSuccessProb μ θ n)| +
        |ψ| * thresholdStrategy θ_cand y :=
    (abs_sub _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg ha0])
  have h2 := mul_le_of_le_one_right (abs_nonneg ψ) ha1
  simpa only [one_mul] using mul_le_mul ht1 (by linarith : |_ - _| ≤ _) (abs_nonneg _) zero_le_one

/-- **Theorem 4 (`th:bandit`), unconditional unbiasedness**: for arbitrary finite-variance
independent VoI laws `μ : ι → Measure ℝ`, the expectation of Algorithm 2's semi-bandit
estimator equals `measThresholdNetworkReward μ ψ (Function.update θ n θ_cand)` unconditionally
(including when `α_n = 0` or `α_n - β_n = 0`). -/
theorem integral_semiBanditProfileEstimate_eq (μ : ι → Measure ℝ)
    [∀ m, IsProbabilityMeasure (μ m)] (hμ : ∀ m, MemLp id 2 (μ m))
    (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    ∫ v, semiBanditProfileEstimate μ ψ θ n θ_cand v ∂(Measure.pi μ) =
      measThresholdNetworkReward μ ψ (Function.update θ n θ_cand) := by
  have hint_id : ∀ m, Integrable (fun x : ℝ ↦ thresholdStrategy (θ m) x * x) (μ m) := fun m ↦ by
    rw [thresholdStrategy_mul_eq_indicator]
    exact ((hμ m).integrable one_le_two).indicator measurableSet_Ioi
  have hint_c1 := integrable_estCollTx μ ψ θ n θ_cand
  have hint_c2 := integrable_estCollSilent μ ψ θ n θ_cand
  have hint_p1n : Integrable (fun y : ℝ ↦ thresholdStrategy θ_cand y * (y - ψ)) (μ n) := by
    rw [show (fun y : ℝ ↦ thresholdStrategy θ_cand y * (y - ψ)) =
      fun y ↦ (Set.Ioi θ_cand).indicator id y - ψ * thresholdStrategy θ_cand y by
        funext y; rw [← thresholdStrategy_mul_eq_indicator]; ring]
    exact (((hμ n).integrable one_le_two).indicator measurableSet_Ioi).sub
      ((integrable_thresholdStrategy_real (μ n) θ_cand).const_mul ψ)
  have hint_ind1 :
      Integrable (fun y : ℝ ↦ indLe (θ n) y * (1 - thresholdStrategy θ_cand y)) (μ n) :=
    integrable_of_abs_le_const ((measurable_indLe (θ n)).mul
      (measurable_const.sub (measurable_thresholdStrategy_real θ_cand))) 1 fun y ↦ by
      dsimp only [indLe]; rw [thresholdStrategy_def]; split_ifs <;> norm_num
  have hint_ind2 :
      Integrable (fun y : ℝ ↦ indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ) (μ n) :=
    integrable_of_abs_le_const (((measurable_indLe (θ n)).mul
      (measurable_const.add (measurable_thresholdStrategy_real θ_cand))).mul measurable_const)
      (2 * |ψ|) fun y ↦ by
      dsimp only [indLe]; rw [thresholdStrategy_def]; split_ifs <;>
        norm_num [abs_mul]; linarith [abs_nonneg ψ]
  have hint1 := integrable_prodOne μ n hint_p1n fun i _ ↦ integrable_indLe (μ i) (θ i)
  have hint2 := integrable_prodOne μ n hint_c1 fun i _ ↦ integrable_const 1
  have hint3 := integrable_prodOne μ n hint_c1 fun i _ ↦ integrable_indLe (μ i) (θ i)
  have hint4 : ∀ m ∈ Finset.univ.erase n, Integrable (prodTwo n m
      (fun y ↦ indLe (θ n) y * (1 - thresholdStrategy θ_cand y))
      (fun y ↦ thresholdStrategy (θ m) y * y) (fun i ↦ indLe (θ i))) (Measure.pi μ) :=
    fun m hm ↦ integrable_prodTwo μ (Finset.ne_of_mem_erase hm) hint_ind1 (hint_id m)
      fun i _ _ ↦ integrable_indLe (μ i) (θ i)
  have hint5 : ∀ m ∈ Finset.univ.erase n, Integrable (prodTwo n m
      (fun y ↦ indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ)
      (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i))) (Measure.pi μ) :=
    fun m hm ↦ integrable_prodTwo μ (Finset.ne_of_mem_erase hm) hint_ind2
      (integrable_thresholdStrategy_real (μ m) (θ m)) fun i _ _ ↦ integrable_indLe (μ i) (θ i)
  have hint6 := integrable_prodOne μ n hint_c2 fun i _ ↦ integrable_const 1
  have hint7 := integrable_prodOne μ n hint_c2 fun i _ ↦ integrable_indLe (μ i) (θ i)
  have hint8 : ∀ m ∈ Finset.univ.erase n, Integrable (prodTwo n m (estCollSilent μ ψ θ n θ_cand)
      (thresholdStrategy (θ m)) (fun i ↦ indLe (θ i))) (Measure.pi μ) :=
    fun m hm ↦ integrable_prodTwo μ (Finset.ne_of_mem_erase hm) hint_c2
      (integrable_thresholdStrategy_real (μ m) (θ m)) fun i _ _ ↦ integrable_indLe (μ i) (θ i)
  have hs4 := integrable_finsetSum _ hint4
  have hs5 := integrable_finsetSum _ hint5
  have hs8 := integrable_finsetSum _ hint8
  let iadd {f g : (ι → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ))
      (hg : Integrable g (Measure.pi μ)) : Integrable (fun v ↦ f v + g v) (Measure.pi μ) :=
    hf.add hg
  let isub {f g : (ι → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ))
      (hg : Integrable g (Measure.pi μ)) : Integrable (fun v ↦ f v - g v) (Measure.pi μ) :=
    hf.sub hg
  let iaddR {f g : ℝ → ℝ} (hf : Integrable f (μ n)) (hg : Integrable g (μ n)) :
      Integrable (fun v ↦ f v + g v) (μ n) := hf.add hg
  let isubR {f g : ℝ → ℝ} (hf : Integrable f (μ n)) (hg : Integrable g (μ n)) :
      Integrable (fun v ↦ f v - g v) (μ n) := hf.sub hg
  simp_rw [semiBanditProfileEstimate_eq_decomp]
  rw [integral_sub (isub (iadd (isub (iadd (isub (iadd hint1 hint2) hint3) hs4) hs5) hint6) hint7)
      hs8,
    integral_sub (iadd (isub (iadd (isub (iadd hint1 hint2) hint3) hs4) hs5) hint6) hint7,
    integral_add (isub (iadd (isub (iadd hint1 hint2) hint3) hs4) hs5) hint6,
    integral_sub (iadd (isub (iadd hint1 hint2) hint3) hs4) hs5,
    integral_add (isub (iadd hint1 hint2) hint3) hs4, integral_sub (iadd hint1 hint2) hint3,
    integral_add hint1 hint2, integral_finsetSum _ hint4, integral_finsetSum _ hint5,
    integral_finsetSum _ hint8]
  simp_rw [integral_prodOne]
  rw [Finset.sum_congr rfl fun m hm ↦ integral_prodTwo μ (Finset.ne_of_mem_erase hm) _ _ _,
    Finset.sum_congr rfl fun m hm ↦ integral_prodTwo μ (Finset.ne_of_mem_erase hm) _ _ _,
    Finset.sum_congr rfl fun m hm ↦ integral_prodTwo μ (Finset.ne_of_mem_erase hm) _ _ _]
  have h1s : (∏ l ∈ Finset.univ.erase n, ∫ _ : ℝ, (1 : ℝ) ∂(μ l)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ by
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hind_prod : ∀ s : Finset ι, (∏ l ∈ s, ∫ x, indLe (θ l) x ∂(μ l)) =
      ∏ l ∈ s, (1 - measNodeTxProb μ θ l) := fun s ↦
    Finset.prod_congr rfl fun l _ ↦ by rw [integral_indLe_eq, measNodeTxProb_def]
  set ζ := measOtherSilenceProb μ θ n; set α := measOtherAnyTxProb μ θ n
  set β := measOtherSingleSuccessProb μ θ n; set μ_neg := measOtherSingleSuccessVoI μ θ n
  set ρBar := measAggTxRate μ θ; set ρn := measNodeTxProb μ θ n
  have hζ_eq : (∏ l ∈ Finset.univ.erase n, ∫ x, indLe (θ l) x ∂(μ l)) = ζ := by
    dsimp only [ζ]; rw [hind_prod, measOtherSilenceProb_def]
  simp_rw [h1s, hζ_eq, mul_one, hind_prod, ← Finset.mul_sum,
    integral_thresholdStrategy_mul_id_eq, integral_thresholdStrategy_eq]
  change (∫ y, thresholdStrategy θ_cand y * (y - ψ) ∂(μ n)) * ζ +
      (∫ y, estCollTx μ ψ θ n θ_cand y ∂(μ n)) - (∫ y, estCollTx μ ψ θ n θ_cand y ∂(μ n)) * ζ +
      (∫ y, indLe (θ n) y * (1 - thresholdStrategy θ_cand y) ∂(μ n)) * μ_neg -
      (∫ y, indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ ∂(μ n)) * β +
      (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) -
      (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) * ζ -
      (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) * β = _
  have hζα : 1 - ζ = α := (measOtherAnyTxProb_def μ θ n).symm
  have hcomb :
      (∫ y, thresholdStrategy θ_cand y * (y - ψ) ∂(μ n)) * ζ +
          (∫ y, estCollTx μ ψ θ n θ_cand y ∂(μ n)) -
          (∫ y, estCollTx μ ψ θ n θ_cand y ∂(μ n)) * ζ +
          (∫ y, indLe (θ n) y * (1 - thresholdStrategy θ_cand y) ∂(μ n)) * μ_neg -
          (∫ y, indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ ∂(μ n)) * β +
          (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) -
          (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) * ζ -
          (∫ y, estCollSilent μ ψ θ n θ_cand y ∂(μ n)) * β =
        ∫ y, (ζ * (thresholdStrategy θ_cand y * (y - ψ)) + α * estCollTx μ ψ θ n θ_cand y +
          μ_neg * (indLe (θ n) y * (1 - thresholdStrategy θ_cand y)) -
          β * (indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ) +
          (α - β) * estCollSilent μ ψ θ n θ_cand y) ∂(μ n) := by
    have ht1 : Integrable (fun y ↦ ζ * (thresholdStrategy θ_cand y * (y - ψ))) (μ n) :=
      hint_p1n.const_mul ζ
    have ht2 : Integrable (fun y ↦ α * estCollTx μ ψ θ n θ_cand y) (μ n) := hint_c1.const_mul α
    have ht3 : Integrable (fun y ↦ μ_neg * (indLe (θ n) y * (1 - thresholdStrategy θ_cand y)))
        (μ n) := hint_ind1.const_mul μ_neg
    have ht4 : Integrable (fun y ↦ β * (indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ))
        (μ n) := hint_ind2.const_mul β
    have ht5 : Integrable (fun y ↦ (α - β) * estCollSilent μ ψ θ n θ_cand y) (μ n) :=
      hint_c2.const_mul (α - β)
    rw [integral_add (isubR (iaddR (iaddR ht1 ht2) ht3) ht4) ht5,
      integral_sub (iaddR (iaddR ht1 ht2) ht3) ht4, integral_add (iaddR ht1 ht2) ht3,
      integral_add ht1 ht2]
    simp only [integral_const_mul]; rw [← hζα]; ring
  rw [hcomb]
  have hpoint :
      (fun y ↦ ζ * (thresholdStrategy θ_cand y * (y - ψ)) + α * estCollTx μ ψ θ n θ_cand y +
          μ_neg * (indLe (θ n) y * (1 - thresholdStrategy θ_cand y)) -
          β * (indLe (θ n) y * (1 + thresholdStrategy θ_cand y) * ψ) +
          (α - β) * estCollSilent μ ψ θ n θ_cand y) =
        fun y ↦ (thresholdStrategy θ_cand y * y) * ζ + (1 - thresholdStrategy θ_cand y) * μ_neg -
          ψ * thresholdStrategy θ_cand y - ψ * (ρBar - ρn) := by
    funext y; dsimp only [estCollTx, estCollSilent]
    have hmul_lam := measOtherAnyTxProb_mul_condVoI_eq μ θ n
    have hmul_agg := measOtherAnyTxProb_mul_div_agg_eq μ θ n ψ
    have hmul_coll := measCollProb_mul_div_eq μ θ n ψ
    have hζα_sum : ζ + α = 1 := by rw [← hζα]; ring
    by_cases hy : θ n < y
    · have hle_y : indLe (θ n) y = 0 := by simp [indLe, not_le.mpr hy]
      rw [thresholdStrategy_of_lt hy, one_mul, hle_y]
      calc _ = ζ * (thresholdStrategy θ_cand y * (y - ψ)) +
            (1 - thresholdStrategy θ_cand y) * (α * measOtherCondVoI μ θ n) -
            α * (ψ * (ρBar - ρn) / α) - α * ψ * thresholdStrategy θ_cand y := by ring
        _ = thresholdStrategy θ_cand y * y * ζ + (1 - thresholdStrategy θ_cand y) * μ_neg -
            ψ * (ζ + α) * thresholdStrategy θ_cand y - ψ * (ρBar - ρn) := by
            rw [hmul_lam, hmul_agg]; ring
        _ = _ := by rw [hζα_sum, mul_one]
    · have hle_y : indLe (θ n) y = 1 := by simp [indLe, not_lt.mp hy]
      rw [thresholdStrategy_of_le (not_lt.mp hy), zero_mul, mul_zero, add_zero, hle_y]
      calc _ = ζ * (thresholdStrategy θ_cand y * (y - ψ)) +
            (1 - thresholdStrategy θ_cand y) * μ_neg - β * (1 + thresholdStrategy θ_cand y) * ψ -
            (α - β) * (ψ * (ρBar - ρn - β) / (α - β)) -
            (α - β) * ψ * thresholdStrategy θ_cand y := by ring
        _ = thresholdStrategy θ_cand y * y * ζ + (1 - thresholdStrategy θ_cand y) * μ_neg -
            ψ * (ζ + α) * thresholdStrategy θ_cand y - ψ * (ρBar - ρn) := by
            rw [hmul_coll]; ring
        _ = _ := by rw [hζα_sum, mul_one]
  have hint_cand_id : Integrable (fun y ↦ thresholdStrategy θ_cand y * y) (μ n) := by
    rw [thresholdStrategy_mul_eq_indicator]
    exact ((hμ n).integrable one_le_two).indicator measurableSet_Ioi
  have ha_i : Integrable (fun y ↦ thresholdStrategy θ_cand y * y * ζ) (μ n) :=
    hint_cand_id.mul_const ζ
  have hb_i : Integrable (fun y ↦ (1 - thresholdStrategy θ_cand y) * μ_neg) (μ n) :=
    (isubR (integrable_const (1 : ℝ)) (integrable_thresholdStrategy_real (μ n) θ_cand)).mul_const
      μ_neg
  have hc_i : Integrable (fun y ↦ ψ * thresholdStrategy θ_cand y) (μ n) :=
    (integrable_thresholdStrategy_real (μ n) θ_cand).const_mul ψ
  have hd_i : Integrable (fun _ : ℝ ↦ ψ * (ρBar - ρn)) (μ n) := integrable_const _
  rw [hpoint, integral_sub (isubR (iaddR ha_i hb_i) hc_i) hd_i, integral_sub (iaddR ha_i hb_i) hc_i,
    integral_add ha_i hb_i, integral_mul_const, integral_mul_const, integral_const_mul,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_sub (integrable_const (1 : ℝ)) (integrable_thresholdStrategy_real (μ n) θ_cand),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_thresholdStrategy_mul_id_eq, integral_thresholdStrategy_eq]
  rw [show (μ n).real (Set.Ioi θ_cand) = measNodeTxProb μ (Function.update θ n θ_cand) n by
      rw [measNodeTxProb_def, Function.update_self],
    measThresholdNetworkReward_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have hsil_self : measOtherSilenceProb μ (Function.update θ n θ_cand) n = ζ := by
    dsimp only [ζ]; rw [measOtherSilenceProb_def, measOtherSilenceProb_def]
    exact Finset.prod_congr rfl fun l hl ↦ by
      rw [measNodeTxProb_def, measNodeTxProb_def, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hother_sum :
      (∑ m ∈ Finset.univ.erase n,
        (measOtherSilenceProb μ (Function.update θ n θ_cand) m *
            (∫ v in Set.Ioi (Function.update θ n θ_cand m), v ∂(μ m)) -
          ψ * measNodeTxProb μ (Function.update θ n θ_cand) m)) =
        (1 - measNodeTxProb μ (Function.update θ n θ_cand) n) * μ_neg - ψ * (ρBar - ρn) := by
    have hterm : ∀ m ∈ Finset.univ.erase n,
        measOtherSilenceProb μ (Function.update θ n θ_cand) m *
            (∫ v in Set.Ioi (Function.update θ n θ_cand m), v ∂(μ m)) -
          ψ * measNodeTxProb μ (Function.update θ n θ_cand) m =
          (1 - measNodeTxProb μ (Function.update θ n θ_cand) n) *
              ((∫ v in Set.Ioi (θ m), v ∂(μ m)) *
                ∏ l ∈ (Finset.univ.erase m).erase n, (1 - measNodeTxProb μ θ l)) -
            ψ * measNodeTxProb μ θ m := fun m hm ↦ by
      have hmn := Finset.ne_of_mem_erase hm
      rw [measOtherSilenceProb_def, ← Finset.mul_prod_erase (Finset.univ.erase m) _
          (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩)]
      simp only [measNodeTxProb_def, Function.update_of_ne hmn]
      rw [Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← measOtherSingleSuccessVoI_def, show ∑ m ∈ Finset.univ.erase n, measNodeTxProb μ θ m =
        ρBar - ρn by
        dsimp only [ρBar, ρn]; rw [measAggTxRate_def,
          ← Finset.add_sum_erase Finset.univ (fun m ↦ measNodeTxProb μ θ m) (Finset.mem_univ n)]
        ring]
  rw [hsil_self, Function.update_self, hother_sum]; ring

end ChannelEstimatorAndTheorem4

end Papers.arxiv_2508_19141

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.Defs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalProbability

/-!
# Sample Complexity, Chernoff Concentration, and Union Bounds for T-AAB

This module formalizes the probabilistic concentration estimates, recovery-threshold bounds, and
Chernoff-based union bounds for Truncated All-About-that-Base (T-AAB) in Appendix Section B
(`sec:complexity`) of `arXiv:2511.02329v1`:

1. **Corrupted-wedge probability (`main.tex:676–677`)**: `corruptedWedgeProb_eq`,
   `corruptedWedgeProb_le`, and `corruptedWedgeProb_le_of_div` establish
   $1 - (1 - q)^2 = q(2 - q) \le 2q$.
2. **One-sided upper-tail Chernoff bound (`eq:chernoff1`, `eq:lambdaij`)**:
   `bernoulli_sum_ge_one_add_mul_le_exp` derives the upper-tail Chernoff inequality under an upper
   bound $\sum_{i \in s} \mathbb{E}[X_i] \le |s| u$ for $\eta \ge 1$, and `badCycleRatio_tail_le`
   specializes to $\eta = 1$ and $u = 2 c_1 / \sqrt{\log n}$, obtaining exponent
   $-\frac{2 c_1}{3 \sqrt{\log n}} |s|$.
3. **Two-sided Chernoff bound and common-neighbor concentration (`eq:chernoff2`, `eq:nij`)**:
   `bernoulli_sum_abs_sub_le_two_mul_exp` and `commonNeighborCount_lower_tail_le` establish the
   lower-tail bound $\Pr(|N_{ij}| \le \frac{1}{2} |s| p_2) \le 2 e^{-\frac{1}{12} p_2 |s|}$.
4. **Recovery threshold lower bound (`eq:lower`, `eq:lower2`)**: `recoveryThreshold_gt_div`,
   `stabilityConst_gt_two`, and `corruption_rate_below_recoveryThreshold` prove
   $4 c_1 / \sqrt{\log n} < \lambda^*(\alpha, \mu)$ whenever $\mu \in [c / \sqrt{\log n}, 1]$ and
   $c_1 < c / (12 e C_\alpha)$.
5. **Chernoff-linked edge tail and union-bound domination**: `edge_badCycleRatio_tail_le`,
   `graph_badCycleRatio_union_tail_le`, and `complexity_success_prob_ge` combine
   `commonNeighborCount_lower_tail_le` and `badCycleRatio_tail_le` via conditional probability to
   derive the global union bound with exact Chernoff exponent $-\frac{c_1}{3\sqrt{\log n}} m p_2$
   and polynomial recovery in the sharp $p = \Omega(n^{-1/2} (\log n)^{3/4})$ regime.
-/

public section

namespace Papers.arxiv_2511_02329

open MeasureTheory ProbabilityTheory Real

/-! ### 1. Corrupted-wedge probability and one-sided upper-tail Chernoff bound -/

/-- Exact probability `1 - (1 - q) ^ 2 = q * (2 - q)` that a 3-cycle wedge is corrupted when its
two incident edges are corrupted independently with probability `q`. -/
theorem corruptedWedgeProb_eq (q : ℝ) :
    1 - (1 - q) ^ 2 = q * (2 - q) := by
  ring

/-- Linear upper bound `1 - (1 - q) ^ 2 ≤ 2 * q` on the corrupted-wedge probability for `0 ≤ q`. -/
theorem corruptedWedgeProb_le {q : ℝ} (hq : 0 ≤ q) :
    1 - (1 - q) ^ 2 ≤ 2 * q := by
  calc
    1 - (1 - q) ^ 2 = q * (2 - q) := corruptedWedgeProb_eq q
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (by linarith) hq
    _ = 2 * q := by ring

/-- Corrupted-wedge probability bound at rate `q = c₁ / sqrtLogN`:
`1 - (1 - c₁ / sqrtLogN) ^ 2 ≤ 2 * c₁ / sqrtLogN` for `0 ≤ c₁` and `0 < sqrtLogN`. -/
theorem corruptedWedgeProb_le_of_div {c₁ sqrtLogN : ℝ} (hc1 : 0 ≤ c₁) (hlog : 0 < sqrtLogN) :
    1 - (1 - c₁ / sqrtLogN) ^ 2 ≤ 2 * c₁ / sqrtLogN := by
  have hq : 0 ≤ c₁ / sqrtLogN := div_nonneg hc1 hlog.le
  calc
    1 - (1 - c₁ / sqrtLogN) ^ 2 ≤ 2 * (c₁ / sqrtLogN) := corruptedWedgeProb_le hq
    _ = 2 * c₁ / sqrtLogN := by ring

/-- **One-sided upper-tail multiplicative Chernoff bound under a mean upper bound**: if `(X i)` are
mutually independent `[0, 1]`-valued random variables on a probability space `(Ω, μ)` with
`∑ i ∈ s, μ[X i] ≤ (s.card : ℝ) * u` (`0 ≤ u`), then for every `η ≥ 1`,
`μ.real {ω | (1 + η) * ((s.card : ℝ) * u) ≤ ∑ i ∈ s, X i ω} ≤
  Real.exp (-(η ^ 2 / (2 + η)) * u * (s.card : ℝ))`. -/
theorem bernoulli_sum_ge_one_add_mul_le_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {u η : ℝ} (hu : 0 ≤ u)
    (hmean : ∑ i ∈ s, μ[X i] ≤ (s.card : ℝ) * u) (hη : 1 ≤ η) :
    μ.real {ω | (1 + η) * ((s.card : ℝ) * u) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(η ^ 2 / (2 + η)) * u * (s.card : ℝ)) := by
  set m : ℝ := ∑ i ∈ s, μ[X i]
  set M : ℝ := (s.card : ℝ) * u
  have hm_nonneg : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hM_nonneg : 0 ≤ M := mul_nonneg (Nat.cast_nonneg s.card) hu
  have hexp_rhs : -(η ^ 2 / (2 + η)) * u * (s.card : ℝ) = -(η ^ 2 / (2 + η)) * M := by
    dsimp only [M]
    ring
  rw [hexp_rhs]
  rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
  · rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
    · rw [← hM0]
      simp only [mul_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hthresh_pos : 0 < (1 + η) * M := mul_pos (by linarith) hM_pos
      have hterm_zero : ∀ i ∈ s, μ[X i] = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ ?_).mp hm0.symm
        exact integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
      have hae_zero : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦ by
        have hint : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
        have hnn : 0 ≤ᵐ[μ] X i := (h01 i hi).mono fun _ hω ↦ hω.1
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp (hterm_zero i hi)
      have hsum_zero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
        filter_upwards [(Filter.eventually_all_finset s).2 hae_zero] with ω hω
        exact Finset.sum_eq_zero fun i hi ↦ hω i hi
      have hnull : μ {ω | (1 + η) * M ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum_zero)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmean
    set δ : ℝ := (1 + η) * M / m - 1
    set t : ℝ := (M - m) / m
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hmean) hm_pos.le
    have hM_eq : M = m * (1 + t) := by
      dsimp only [t]
      field_simp [hm_pos.ne']
      ring
    have hδ_eq : δ = η + (1 + η) * t := by
      dsimp only [δ, t]
      field_simp [hm_pos.ne']
      ring
    have hδ_nonneg : 0 ≤ δ := by
      rw [hδ_eq]
      nlinarith
    have hthresh_eq : (1 + δ) * m = (1 + η) * M := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hchern := h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ_nonneg
    have hset_eq : {ω | (1 + η) * M ≤ ∑ i ∈ s, X i ω} =
        {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hthresh_eq]
    rw [hset_eq]
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have h2eta_pos : 0 < 2 + η := by linarith
    have h2delta_pos : 0 < 2 + δ := by linarith
    have h2delta3_pos : 0 < 2 + 2 * δ / 3 := by linarith
    have hcross : η ^ 2 * M * (2 + δ) ≤ m * δ ^ 2 * (2 + η) := by
      have hdiff : m * δ ^ 2 * (2 + η) - η ^ 2 * M * (2 + δ) =
          m * (η * (4 + 3 * η) * t + (1 + η) * (2 + 3 * η) * t ^ 2) := by
        rw [hM_eq, hδ_eq]
        ring
      have hpoly_nonneg :
          0 ≤ m * (η * (4 + 3 * η) * t + (1 + η) * (2 + 3 * η) * t ^ 2) := by
        have h1 : 0 ≤ η * (4 + 3 * η) * t := mul_nonneg (by nlinarith) ht_nonneg
        have h2 : 0 ≤ (1 + η) * (2 + 3 * η) * t ^ 2 :=
          mul_nonneg (by nlinarith) (sq_nonneg t)
        exact mul_nonneg hm_pos.le (add_nonneg h1 h2)
      linarith
    have hstep1 : (η ^ 2 / (2 + η)) * M ≤ m * δ ^ 2 / (2 + δ) := by
      rw [show (η ^ 2 / (2 + η)) * M = η ^ 2 * M / (2 + η) by ring]
      exact (div_le_div_iff₀ h2eta_pos h2delta_pos).mpr hcross
    have hstep2 : m * δ ^ 2 / (2 + δ) ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
      div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (sq_nonneg δ)) h2delta3_pos
        (by linarith)
    have hneg_eq : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
    linarith

/-- Specialization of the one-sided Chernoff bound at `η = 1` and `u = 2 * c₁ / sqrtLogN` for
the bad-wedge indicator sum over common neighbors (`eq:lambdaij`). -/
theorem badCycleRatio_tail_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {c₁ sqrtLogN : ℝ}
    (hc1 : 0 ≤ c₁) (hlog : 0 < sqrtLogN)
    (hmean : ∑ i ∈ s, μ[X i] ≤ (s.card : ℝ) * (2 * (c₁ / sqrtLogN))) :
    μ.real {ω | (4 * c₁ / sqrtLogN) * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(2 * c₁ / (3 * sqrtLogN)) * (s.card : ℝ)) := by
  have hu : 0 ≤ 2 * (c₁ / sqrtLogN) := mul_nonneg zero_le_two (div_nonneg hc1 hlog.le)
  have hchern := bernoulli_sum_ge_one_add_mul_le_exp h_indep hX h01 hu hmean (le_refl (1 : ℝ))
  have hset : {ω | (4 * c₁ / sqrtLogN) * (s.card : ℝ) ≤ ∑ i ∈ s, X i ω} =
      {ω | (1 + 1) * ((s.card : ℝ) * (2 * (c₁ / sqrtLogN))) ≤ ∑ i ∈ s, X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    ring_nf
  have hexp : -((1 : ℝ) ^ 2 / (2 + 1)) * (2 * (c₁ / sqrtLogN)) * (s.card : ℝ) =
      -(2 * c₁ / (3 * sqrtLogN)) * (s.card : ℝ) := by
    ring
  rw [hset, ← hexp]
  exact hchern

/-! ### 2. Two-sided Chernoff bound and common-neighbor concentration -/

/-- **Two-sided multiplicative Chernoff bound (`eq:chernoff2`)**: for mutually independent
`[0, 1]`-valued random variables `(X i)_{i ∈ s}` with total expectation
`∑ i ∈ s, μ[X i] = (s.card : ℝ) * p` (`0 ≤ p`) and every `η ∈ [0, 1]`,
`μ.real {ω | η * ((s.card : ℝ) * p) ≤ |∑ i ∈ s, X i ω - (s.card : ℝ) * p|} ≤
  2 * Real.exp (-(η ^ 2 / 3) * p * (s.card : ℝ))`. -/
theorem bernoulli_sum_abs_sub_le_two_mul_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {p η : ℝ} (hp : 0 ≤ p)
    (hmean : ∑ i ∈ s, μ[X i] = (s.card : ℝ) * p) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    μ.real {ω | η * ((s.card : ℝ) * p) ≤ |∑ i ∈ s, X i ω - (s.card : ℝ) * p|} ≤
      2 * Real.exp (-(η ^ 2 / 3) * p * (s.card : ℝ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := (s.card : ℝ) * p
  have hm_nonneg : 0 ≤ m := mul_nonneg (Nat.cast_nonneg s.card) hp
  have hsub : {ω | η * m ≤ |∑ i ∈ s, X i ω - m|} ⊆
      {ω | (1 + η) * m ≤ ∑ i ∈ s, X i ω} ∪
        {ω | ∑ i ∈ s, X i ω ≤ (1 - η) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with hge | hle
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hunion : μ.real {ω | η * m ≤ |∑ i ∈ s, X i ω - m|} ≤
      μ.real {ω | (1 + η) * m ≤ ∑ i ∈ s, X i ω} +
        μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - η) * m} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hup : μ.real {ω | (1 + η) * m ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(η ^ 2 / 3) * p * (s.card : ℝ)) := by
    have h := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hη0 hη1
    rw [hmean] at h
    have hexp : -m * η ^ 2 / 3 = -(η ^ 2 / 3) * p * (s.card : ℝ) := by
      dsimp only [m]
      ring
    rwa [hexp] at h
  have hlow : μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - η) * m} ≤
      Real.exp (-(η ^ 2 / 3) * p * (s.card : ℝ)) := by
    have h := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hη0
    rw [hmean] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hdiv : m * η ^ 2 / 3 ≤ m * η ^ 2 / 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hm_nonneg (sq_nonneg η)) (by norm_num) (by norm_num)
    have hneg1 : -m * η ^ 2 / 2 = -(m * η ^ 2 / 2) := by ring
    have hneg2 : -(η ^ 2 / 3) * p * (s.card : ℝ) = -(m * η ^ 2 / 3) := by
      dsimp only [m]
      ring
    linarith
  linarith

/-- Lower-tail specialization at `η = 1 / 2` for common-neighbor counts (`eq:nij`):
`μ.real {ω | ∑ i ∈ s, Y i ω ≤ (1 / 2) * ((s.card : ℝ) * p2)} ≤
  2 * Real.exp (-(1 / 12 : ℝ) * p2 * (s.card : ℝ))`. -/
theorem commonNeighborCount_lower_tail_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun Y μ)
    {s : Finset ι} (hY : ∀ i ∈ s, AEMeasurable (Y i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1) {p2 : ℝ} (hp2 : 0 ≤ p2)
    (hmean : ∑ i ∈ s, μ[Y i] = (s.card : ℝ) * p2) :
    μ.real {ω | ∑ i ∈ s, Y i ω ≤ (1 / 2 : ℝ) * ((s.card : ℝ) * p2)} ≤
      2 * Real.exp (-(1 / 12 : ℝ) * p2 * (s.card : ℝ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hsub : {ω | ∑ i ∈ s, Y i ω ≤ (1 / 2 : ℝ) * ((s.card : ℝ) * p2)} ⊆
      {ω | (1 / 2 : ℝ) * ((s.card : ℝ) * p2) ≤
        |∑ i ∈ s, Y i ω - (s.card : ℝ) * p2|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_abs.mpr (Or.inr (by linarith))
  have htwo := bernoulli_sum_abs_sub_le_two_mul_exp h_indep hY h01 hp2 hmean
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hexp : -((1 / 2 : ℝ) ^ 2 / 3) * p2 * (s.card : ℝ) =
      -(1 / 12 : ℝ) * p2 * (s.card : ℝ) := by
    ring
  rw [hexp] at htwo
  exact (measureReal_mono hsub).trans htwo

/-! ### 3. Exact-recovery threshold lower bound and corruption rate condition -/

/-- Strict lower bound `μ / (3 * Real.exp 1 * C) < recoveryThreshold C μ` whenever `0 < C`,
`0 < μ`, and `2 ≤ Real.exp 1 * C / μ` (`eq:lower`). -/
theorem recoveryThreshold_gt_div {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hK : 2 ≤ Real.exp 1 * C / μ) :
    μ / (3 * Real.exp 1 * C) < recoveryThreshold C μ := by
  set K : ℝ := Real.exp 1 * C / μ
  have hK_pos : 0 < K := div_pos (mul_pos (Real.exp_pos 1) hC) hμ
  have hsqrt_eq : Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ =
      Real.sqrt (K * (2 + K)) := by
    have hmul : Real.exp 1 * C * (2 * μ + Real.exp 1 * C) = μ ^ 2 * (K * (2 + K)) := by
      dsimp only [K]
      field_simp [hμ.ne']
    rw [hmul, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_div_cancel_left₀ _ hμ.ne']
  have hden_pos : 0 < 1 + K + Real.sqrt (K * (2 + K)) := by positivity
  have hthr_eq : recoveryThreshold C μ = 1 / (1 + K + Real.sqrt (K * (2 + K))) := by
    rw [recoveryThreshold_def]
    change 1 + K - Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ =
      1 / (1 + K + Real.sqrt (K * (2 + K)))
    rw [hsqrt_eq, eq_div_iff hden_pos.ne']
    have hsq : Real.sqrt (K * (2 + K)) ^ 2 = K * (2 + K) := Real.sq_sqrt (by positivity)
    nlinarith only [hsq]
  have h2K_pos : 0 < 2 * K - 1 := by linarith
  have hsq_lt : K * (2 + K) < (2 * K - 1) ^ 2 := by
    have hdiff : (2 * K - 1) ^ 2 - K * (2 + K) = 3 * K * (K - 2) + 1 := by ring
    have hge : 0 ≤ 3 * K * (K - 2) := mul_nonneg (by positivity) (sub_nonneg.mpr hK)
    linarith
  have hsqrt_lt : Real.sqrt (K * (2 + K)) < 2 * K - 1 :=
    (Real.sqrt_lt' h2K_pos).mpr hsq_lt
  have hden_lt : 1 + K + Real.sqrt (K * (2 + K)) < 3 * K := by linarith
  have hinv : 1 / (3 * K) < recoveryThreshold C μ := by
    rw [hthr_eq]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  have hdiv_eq : μ / (3 * Real.exp 1 * C) = 1 / (3 * K) := by
    dsimp only [K]
    field_simp [hμ.ne', hC.ne', (Real.exp_pos 1).ne']
  rwa [hdiv_eq]

/-- For every opening angle `α ∈ (0, π / 2)`, the clean-edge stability constant satisfies
`2 < stabilityConst α`. -/
theorem stabilityConst_gt_two {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    2 < stabilityConst α := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  have hsin_sq_pos : 0 < Real.sin α ^ 2 := sq_pos_of_pos hsin_pos
  have hcos_sq_lt : Real.cos α ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq α, hsin_sq_pos]
  have hrad_gt : (1 : ℝ) ^ 2 < 5 - 4 * Real.cos α ^ 2 := by linarith
  have hsqrt_gt : 1 < Real.sqrt (5 - 4 * Real.cos α ^ 2) :=
    Real.lt_sqrt_of_sq_lt hrad_gt
  have hnum_gt : 2 < 2 * (Real.cos α + Real.sqrt (5 - 4 * Real.cos α ^ 2)) := by
    linarith
  have hsin_sq_le : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
  have hmul_lt : 2 * Real.sin α ^ 2 <
      2 * (Real.cos α + Real.sqrt (5 - 4 * Real.cos α ^ 2)) := by
    linarith
  rw [stabilityConst_def, lt_div_iff₀ hsin_sq_pos]
  exact hmul_lt

/-- Sufficient corruption-rate bound for exact recovery (`eq:lower2`): if `0 < α < π / 2`,
`c / sqrtLogN ≤ μ ≤ 1` (`0 < c`, `0 < sqrtLogN`), and
`c₁ < c / (12 * Real.exp 1 * stabilityConst α)`, then
`4 * c₁ / sqrtLogN < recoveryThreshold (stabilityConst α) μ`. -/
theorem corruption_rate_below_recoveryThreshold {α c sqrtLogN μ c₁ : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi / 2) (hc : 0 < c) (hlog : 0 < sqrtLogN)
    (hμ_low : c / sqrtLogN ≤ μ) (hμ_high : μ ≤ 1)
    (hc1_lt : c₁ < c / (12 * Real.exp 1 * stabilityConst α)) :
    4 * c₁ / sqrtLogN < recoveryThreshold (stabilityConst α) μ := by
  have hC_gt : 2 < stabilityConst α := stabilityConst_gt_two hα0 hαpi
  have hC_pos : 0 < stabilityConst α := by linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hc hlog) hμ_low
  have he_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hmul_ge : 2 ≤ Real.exp 1 * stabilityConst α := by nlinarith
  have hK_ge : 2 ≤ Real.exp 1 * stabilityConst α / μ := (le_div_iff₀ hμ_pos).mpr (by nlinarith)
  have hthr_gt : μ / (3 * Real.exp 1 * stabilityConst α) <
      recoveryThreshold (stabilityConst α) μ :=
    recoveryThreshold_gt_div hC_pos hμ_pos hK_ge
  have hden_pos : 0 < 3 * Real.exp 1 * stabilityConst α := by positivity
  have h12_pos : 0 < 12 * Real.exp 1 * stabilityConst α := by positivity
  have h12_lt : c₁ * (12 * Real.exp 1 * stabilityConst α) < c := (lt_div_iff₀ h12_pos).mp hc1_lt
  have h4c1_lt : 4 * c₁ < c / (3 * Real.exp 1 * stabilityConst α) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hstep1 : 4 * c₁ / sqrtLogN < (c / (3 * Real.exp 1 * stabilityConst α)) / sqrtLogN :=
    div_lt_div_of_pos_right h4c1_lt hlog
  have hstep2 : (c / (3 * Real.exp 1 * stabilityConst α)) / sqrtLogN =
      (c / sqrtLogN) / (3 * Real.exp 1 * stabilityConst α) := by
    ring
  have hstep3 : (c / sqrtLogN) / (3 * Real.exp 1 * stabilityConst α) ≤
      μ / (3 * Real.exp 1 * stabilityConst α) :=
    div_le_div_of_nonneg_right hμ_low hden_pos.le
  linarith

/-! ### 4. Chernoff-linked edge tail and union-bound domination -/

/-- **Chernoff-linked single-edge bad-cycle ratio tail bound**: combines
`commonNeighborCount_lower_tail_le` (`eq:nij`) on the random common-neighbor subset `N ω ⊆ s`
with `badCycleRatio_tail_le` (`eq:lambdaij`) conditioned on `{ω | N ω = K}` for every large
realization `K` (`(1 / 2) * (s.card * p2) < K.card`), yielding the exact Chernoff exponent
`-(c₁ / (3 * sqrtLogN)) * (s.card * p2)` with `sqrtLogN` in the denominator. -/
theorem edge_badCycleRatio_tail_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    {s : Finset ι} (N : Ω → Finset ι) (hN_sub : ∀ ω, N ω ⊆ s)
    (hN_meas : ∀ K ∈ s.powerset, MeasurableSet {ω | N ω = K})
    (X : ι → Ω → ℝ) (hX_meas : ∀ k ∈ s, AEMeasurable (X k) μ)
    (hX_01 : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {p2 c₁ sqrtLogN : ℝ} (hp2 : 0 ≤ p2) (hc1 : 0 ≤ c₁) (hlog : 0 < sqrtLogN)
    (hY_indep : ProbabilityTheory.iIndepFun
      (fun k ω ↦ if k ∈ N ω then (1 : ℝ) else 0) μ)
    (hY_mean : ∑ k ∈ s, μ[fun ω ↦ if k ∈ N ω then (1 : ℝ) else 0] = (s.card : ℝ) * p2)
    (hX_cond_indep : ∀ K ∈ s.powerset, (1 / 2 : ℝ) * ((s.card : ℝ) * p2) < (K.card : ℝ) →
      μ {ω | N ω = K} ≠ 0 → ProbabilityTheory.iIndepFun X (μ[|{ω | N ω = K}]))
    (hX_cond_mean : ∀ K ∈ s.powerset, (1 / 2 : ℝ) * ((s.card : ℝ) * p2) < (K.card : ℝ) →
      μ {ω | N ω = K} ≠ 0 →
      ∑ k ∈ K, (μ[|{ω | N ω = K}])[X k] ≤ (K.card : ℝ) * (2 * (c₁ / sqrtLogN))) :
    μ.real {ω | (4 * c₁ / sqrtLogN) * ((N ω).card : ℝ) ≤ ∑ k ∈ N ω, X k ω} ≤
      Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) +
        2 * Real.exp (-(1 / 12 : ℝ) * p2 * (s.card : ℝ)) := by
  let E_ratio : Set Ω :=
    {ω | (4 * c₁ / sqrtLogN) * ((N ω).card : ℝ) ≤ ∑ k ∈ N ω, X k ω}
  let E_small : Set Ω :=
    {ω | ((N ω).card : ℝ) ≤ (1 / 2 : ℝ) * ((s.card : ℝ) * p2)}
  let S_good : Finset (Finset ι) :=
    s.powerset.filter fun K ↦ (1 / 2 : ℝ) * ((s.card : ℝ) * p2) < (K.card : ℝ)
  let A : Finset ι → Set Ω := fun K ↦ {ω | N ω = K}
  let B : Finset ι → Set Ω :=
    fun K ↦ {ω | (4 * c₁ / sqrtLogN) * (K.card : ℝ) ≤ ∑ k ∈ K, X k ω}
  have hsub : E_ratio ⊆ E_small ∪ ⋃ K ∈ S_good, A K ∩ B K := by
    intro ω hω
    rcases le_or_gt ((N ω).card : ℝ) ((1 / 2 : ℝ) * ((s.card : ℝ) * p2)) with hle | hgt
    · exact Or.inl hle
    · refine Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hN_sub ω), hgt⟩) ⟨rfl, hω⟩)
  have hunion : μ.real E_ratio ≤ μ.real E_small + μ.real (⋃ K ∈ S_good, A K ∩ B K) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsmall_le : μ.real E_small ≤ 2 * Real.exp (-(1 / 12 : ℝ) * p2 * (s.card : ℝ)) := by
    let Y : ι → Ω → ℝ := fun k ω ↦ if k ∈ N ω then (1 : ℝ) else 0
    have hY_sum : ∀ ω, ∑ k ∈ s, Y k ω = ((N ω).card : ℝ) := fun ω ↦ by
      dsimp only [Y]
      rw [Finset.sum_boole]
      have hfilt : s.filter (fun k ↦ k ∈ N ω) = N ω := by
        ext k
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hk ↦ hN_sub ω hk
      rw [hfilt]
    have hE_eq : E_small =
        {ω | ∑ k ∈ s, Y k ω ≤ (1 / 2 : ℝ) * ((s.card : ℝ) * p2)} := by
      ext ω
      simp only [E_small, Set.mem_ofPred_eq, hY_sum ω]
    have hY_meas : ∀ k ∈ s, AEMeasurable (Y k) μ := by
      intro k _
      have hset_eq : {ω | k ∈ N ω} =
          ⋃ K ∈ s.powerset.filter (fun K ↦ k ∈ K), {ω | N ω = K} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
          exists_prop]
        exact ⟨fun hk ↦ ⟨N ω, ⟨hN_sub ω, hk⟩, rfl⟩, fun ⟨K, ⟨_, hk⟩, hEq⟩ ↦ hEq ▸ hk⟩
      have hm_mem : MeasurableSet {ω | k ∈ N ω} := by
        rw [hset_eq]
        exact Finset.measurableSet_biUnion _ fun K hK ↦
          hN_meas K (Finset.mem_filter.mp hK).1
      exact (Measurable.ite hm_mem measurable_const measurable_const).aemeasurable
    have hY_01 : ∀ k ∈ s, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1 := fun k _ ↦
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Y]
        split_ifs <;> norm_num
    rw [hE_eq]
    exact commonNeighborCount_lower_tail_le hY_indep hY_meas hY_01 hp2 hY_mean
  have hterm_le : ∀ K ∈ S_good,
      μ.real (A K ∩ B K) ≤
        Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) * μ.real (A K) := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hK_pow, hK_card⟩
    by_cases hAK0 : μ (A K) = 0
    · have hinter0 : μ (A K ∩ B K) = 0 :=
        measure_mono_null Set.inter_subset_left hAK0
      rw [measureReal_def, hinter0, ENNReal.toReal_zero]
      positivity
    · have hAK_meas : MeasurableSet (A K) := hN_meas K hK_pow
      let ν : Measure Ω := μ[|A K]
      have hν_prob : IsProbabilityMeasure ν :=
        ⟨by
          dsimp only [ν]
          rw [ProbabilityTheory.cond_apply hAK_meas μ Set.univ, Set.inter_univ,
            ENNReal.inv_mul_cancel hAK0 (measure_ne_top μ (A K))]⟩
      have hX_meas_ν : ∀ k ∈ K, AEMeasurable (X k) ν := fun k hk ↦
        (hX_meas k (Finset.mem_powerset.mp hK_pow hk)).restrict.smul_measure _
      have hX_01_ν : ∀ k ∈ K, ∀ᵐ ω ∂ν, X k ω ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
        dsimp only [ν, ProbabilityTheory.cond]
        exact Measure.ae_smul_measure
          (ae_restrict_of_ae (hX_01 k (Finset.mem_powerset.mp hK_pow hk))) _
      have hchern := badCycleRatio_tail_le (hX_cond_indep K hK_pow hK_card hAK0)
        hX_meas_ν hX_01_ν hc1 hlog (hX_cond_mean K hK_pow hK_card hAK0)
      have hexp_mono :
          Real.exp (-(2 * c₁ / (3 * sqrtLogN)) * (K.card : ℝ)) ≤
            Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) := by
        rw [Real.exp_le_exp]
        have hrate_nn : 0 ≤ 2 * c₁ / (3 * sqrtLogN) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hK_card.le hrate_nn
        have heq : (2 * c₁ / (3 * sqrtLogN)) * ((1 / 2 : ℝ) * ((s.card : ℝ) * p2)) =
            (c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2) := by
          ring
        linarith
      have hν_le : ν.real (B K) ≤
          Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) :=
        hchern.trans hexp_mono
      have hinter_eq : μ.real (A K ∩ B K) = μ.real (A K) * ν.real (B K) := by
        have hcond := ProbabilityTheory.cond_apply hAK_meas μ (B K)
        change ν (B K) = (μ (A K))⁻¹ * μ (A K ∩ B K) at hcond
        have hreal : ν.real (B K) = (μ.real (A K))⁻¹ * μ.real (A K ∩ B K) := by
          rw [measureReal_def, hcond, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
            measureReal_def]
        have hAK_pos : 0 < μ.real (A K) :=
          ENNReal.toReal_pos hAK0 (measure_ne_top μ (A K))
        rw [hreal]
        field_simp [hAK_pos.ne']
      rw [hinter_eq]
      calc μ.real (A K) * ν.real (B K)
          ≤ μ.real (A K) * Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) :=
            mul_le_mul_of_nonneg_left hν_le measureReal_nonneg
        _ = Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) * μ.real (A K) :=
            mul_comm _ _
  have hbiUnion_le : μ.real (⋃ K ∈ S_good, A K ∩ B K) ≤
      Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) := by
    calc μ.real (⋃ K ∈ S_good, A K ∩ B K)
        ≤ ∑ K ∈ S_good, μ.real (A K ∩ B K) :=
          measureReal_biUnion_finset_le S_good (fun K ↦ A K ∩ B K)
      _ ≤ ∑ K ∈ S_good,
            Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) * μ.real (A K) :=
          Finset.sum_le_sum hterm_le
      _ = Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) *
            ∑ K ∈ S_good, μ.real (A K) :=
          (Finset.mul_sum _ _ _).symm
      _ = Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) *
            μ.real (⋃ K ∈ S_good, A K) := by
          congr 1
          refine (measureReal_biUnion_finset ?_ (fun K hK ↦
            hN_meas K (Finset.mem_filter.mp hK).1)).symm
          intro K₁ _ K₂ _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_iff]
          intro ω ⟨h1, h2⟩
          exact hne (h1.symm.trans h2)
      _ ≤ Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (Real.exp_pos _).le
      _ = Real.exp (-(c₁ / (3 * sqrtLogN)) * ((s.card : ℝ) * p2)) := mul_one _
  linarith

/-- **Union-bound domination over edge events**: given a finite family of edge events `E_bad e`
indexed by `e ∈ E` (`(E.card : ℝ) ≤ (n : ℝ) ^ 2`), each bounded by `edge_badCycleRatio_tail_le`
with candidate common-neighbor weight `m ≥ 0` and `p2 ≥ 0`, the union probability satisfies
`μ.real (⋃ e ∈ E, E_bad e) ≤
  3 * (n : ℝ) ^ 2 * Real.exp (-min (c₁ / (3 * sqrtLogN)) (1 / 12) * (m * p2))`. -/
theorem graph_badCycleRatio_union_tail_le {Ω ε : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω}
    (E : Finset ε) {n : ℕ} (hE_card : (E.card : ℝ) ≤ (n : ℝ) ^ 2)
    (E_bad : ε → Set Ω) {m p2 c₁ sqrtLogN : ℝ} (hm : 0 ≤ m) (hp2 : 0 ≤ p2)
    (hEdge : ∀ e ∈ E, μ.real (E_bad e) ≤
      Real.exp (-(c₁ / (3 * sqrtLogN)) * (m * p2)) +
        2 * Real.exp (-(1 / 12 : ℝ) * p2 * m)) :
    μ.real (⋃ e ∈ E, E_bad e) ≤
      3 * (n : ℝ) ^ 2 * Real.exp (-min (c₁ / (3 * sqrtLogN)) (1 / 12) * (m * p2)) := by
  classical
  set r : ℝ := min (c₁ / (3 * sqrtLogN)) (1 / 12)
  have hmp2_nn : 0 ≤ m * p2 := mul_nonneg hm hp2
  have hr1 : -(c₁ / (3 * sqrtLogN)) * (m * p2) ≤ -r * (m * p2) :=
    mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hmp2_nn
  have hr2 : -(1 / 12 : ℝ) * p2 * m ≤ -r * (m * p2) := by
    have hmin : r ≤ 1 / 12 := min_le_right _ _
    nlinarith
  have hexp1 : Real.exp (-(c₁ / (3 * sqrtLogN)) * (m * p2)) ≤ Real.exp (-r * (m * p2)) :=
    Real.exp_le_exp.mpr hr1
  have hexp2 : Real.exp (-(1 / 12 : ℝ) * p2 * m) ≤ Real.exp (-r * (m * p2)) :=
    Real.exp_le_exp.mpr hr2
  have hsum_le : ∑ e ∈ E, μ.real (E_bad e) ≤
      (E.card : ℝ) * (3 * Real.exp (-r * (m * p2))) := by
    calc ∑ e ∈ E, μ.real (E_bad e)
        ≤ ∑ _e ∈ E, (3 * Real.exp (-r * (m * p2))) :=
          Finset.sum_le_sum fun e he ↦ by linarith [hEdge e he, hexp1, hexp2]
      _ = (E.card : ℝ) * (3 * Real.exp (-r * (m * p2))) := by simp
  have hbi : μ.real (⋃ e ∈ E, E_bad e) ≤ ∑ e ∈ E, μ.real (E_bad e) :=
    measureReal_biUnion_finset_le E E_bad
  have hmul_E : (E.card : ℝ) * (3 * Real.exp (-r * (m * p2))) ≤
      (n : ℝ) ^ 2 * (3 * Real.exp (-r * (m * p2))) :=
    mul_le_mul_of_nonneg_right hE_card (by positivity)
  linarith

/-- **Polynomial success-probability lower bound under the sharp `p = Ω(n^{-1/2} (log n)^{3/4})`
connectivity regime**: whenever `3 ≤ n` (so `1 < Real.log n`), `(n : ℝ) / 2 ≤ m`,
`p ≥ c₀ * (Real.log n) ^ (3 / 4 : ℝ) / Real.sqrt n` (`0 ≤ c₀`), and `pBad` satisfies
`graph_badCycleRatio_union_tail_le`, we have
`1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤ 1 - pBad`. -/
theorem complexity_success_prob_ge {n : ℕ} {m c₁ c₀ p pBad : ℝ}
    (hn : 3 ≤ n) (hm : (n : ℝ) / 2 ≤ m) (hc1 : 0 ≤ c₁) (hc0 : 0 ≤ c₀)
    (hp : c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ p)
    (hpBad : pBad ≤ 3 * (n : ℝ) ^ 2 *
      Real.exp (-min (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) * (m * p ^ 2))) :
    1 - 3 * (n : ℝ) ^ (2 - min (c₁ / 6) (1 / 24) * c₀ ^ 2) ≤ 1 - pBad := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h3_le
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_log
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hnum_nn : 0 ≤ c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) := by positivity
  have hp_sq : (c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ)) ^ 2 ≤ p ^ 2 :=
    pow_le_pow_left₀ hnum_nn hp 2
  have hrpow_sq : ((Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 =
      Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) := by
    rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) 2,
      ← Real.rpow_mul hlog_pos.le, Real.sqrt_eq_rpow]
    have hexp_add : (3 / 4 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) + (1 : ℕ) := by norm_num
    rw [hexp_add, Real.rpow_add hlog_pos, Real.rpow_natCast, pow_one]
  have hnp2_lb : c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
      (n : ℝ) * p ^ 2 := by
    have hmul_n := mul_le_mul_of_nonneg_left hp_sq hn_pos.le
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have heq : (n : ℝ) * (c₀ * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ)) ^ 2 =
        c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) := by
      rw [div_pow, mul_pow, hsq_n, hrpow_sq]
      field_simp [hn_pos.ne']
    linarith
  have hmp2_lb : (1 / 2 : ℝ) * (c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) ≤
      m * p ^ 2 := by
    have h1 : (n : ℝ) / 2 * p ^ 2 ≤ m * p ^ 2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg p)
    linarith
  set r₀ : ℝ := min (c₁ / 6) (1 / 24)
  have hr₀_nn : 0 ≤ r₀ := le_min (by positivity) (by norm_num)
  have hrate_lb : r₀ * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
      min (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) * (m * p ^ 2) := by
    have hterm1 : r₀ * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
        (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) * (m * p ^ 2) := by
      have hr1 : r₀ ≤ c₁ / 6 := min_le_left _ _
      have hmul1 : (c₁ / 6) * (c₀ ^ 2 * Real.log (n : ℝ)) =
          (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((1 / 2 : ℝ) * (c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) := by
        field_simp [hsqrt_log_pos.ne']
        ring
      have hmul2 : (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((1 / 2 : ℝ) * (c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) ≤
          (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) * (m * p ^ 2) :=
        mul_le_mul_of_nonneg_left hmp2_lb (by positivity)
      have hmul0 : r₀ * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
          (c₁ / 6) * (c₀ ^ 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      linarith
    have hterm2 : r₀ * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
        (1 / 12 : ℝ) * (m * p ^ 2) := by
      have hr2 : r₀ ≤ 1 / 24 := min_le_right _ _
      have hsqrt_gt1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt h1_lt_log.le
      have h1 : (1 / 24 : ℝ) * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
          (1 / 12 : ℝ) *
            ((1 / 2 : ℝ) * (c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) := by
        have hid : (1 / 24 : ℝ) * (c₀ ^ 2 * Real.log (n : ℝ)) =
            (1 / 12 : ℝ) * ((1 / 2 : ℝ) * (c₀ ^ 2 * 1 * Real.log (n : ℝ))) := by ring
        rw [hid]
        gcongr
      have h2 : (1 / 12 : ℝ) *
            ((1 / 2 : ℝ) * (c₀ ^ 2 * Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) ≤
          (1 / 12 : ℝ) * (m * p ^ 2) :=
        mul_le_mul_of_nonneg_left hmp2_lb (by norm_num)
      have h0 : r₀ * (c₀ ^ 2 * Real.log (n : ℝ)) ≤
          (1 / 24 : ℝ) * (c₀ ^ 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
      linarith
    rcases le_total (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) with hmin | hmin
    · rwa [min_eq_left hmin]
    · rwa [min_eq_right hmin]
  have hexp_rpow : (n : ℝ) ^ 2 *
      Real.exp (-min (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) * (m * p ^ 2)) ≤
      (n : ℝ) ^ (2 - r₀ * c₀ ^ 2) := by
    have hexp_le :
        Real.exp (-min (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) * (m * p ^ 2)) ≤
          Real.exp (-(r₀ * c₀ ^ 2) * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (n : ℝ))
    have hrpow_eq : (n : ℝ) ^ (2 - r₀ * c₀ ^ 2) =
        (n : ℝ) ^ 2 * Real.exp (-(r₀ * c₀ ^ 2) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_sub, Real.exp_sub, ← Real.rpow_def_of_pos hn_pos,
        Real.rpow_ofNat, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    rw [hrpow_eq]
    exact hmul
  have hcomb : pBad ≤ 3 * (n : ℝ) ^ (2 - r₀ * c₀ ^ 2) := by
    have h3 : 3 * ((n : ℝ) ^ 2 *
        Real.exp (-min (c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) (1 / 12) * (m * p ^ 2))) ≤
        3 * (n : ℝ) ^ (2 - r₀ * c₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_rpow (by norm_num)
    linarith
  linarith

end Papers.arxiv_2511_02329

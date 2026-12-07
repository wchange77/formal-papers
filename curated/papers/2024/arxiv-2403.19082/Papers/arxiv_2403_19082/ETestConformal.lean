module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Balinsky, A. D. Balinsky, "Enhancing
   Conformal Prediction Using E-Test Statistics", arXiv:2403.19082 (v1),
   https://arxiv.org/abs/2403.19082v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_19082.ConformalPValue

/-!
# Main E-Test Conformal Prediction Theorem, Corollary 1.1, and the BB-Predictor

This module formalizes Section 2 (*Main Result*) of A. A. Balinsky and A. D. Balinsky,
*Enhancing Conformal Prediction Using E-Test Statistics* (`arXiv:2403.19082v1`):

1. **Normalized e-test statistics $F_i$ and $F = F_{n+1}$** (lines 88–115):
   `tupleEmpiricalMean`, `tupleEStatistic`, `empiricalMeanAll`, `eStatisticCoord`, and
   `eStatistic`, together with permutation equivariance, pointwise boundedness
   $0 \le F_i \le n + 1$, automatic integrability, identical distribution of $F_1, \ldots, F_{n+1}$
   under `ExchangeableAt`, the pointwise sum identity $\sum_{i=1}^{n+1} F_i = n + 1$, the
   expectation identity $\mathbf{E}(\sum_{i=1}^{n+1} F_i) = (n + 1)\mathbf{E}(F)$, and
   **Theorem 1** (`\label{main_result}`, `integral_eStatistic_eq_one`,
   `measure_eStatistic_ge_inv_le`, `theorem_main_result`):
   $$\mathbf{E}(F) = 1 \quad \text{and} \quad P\{F \ge 1 / \alpha\} \le \alpha \quad (\alpha > 0).$$
2. **Algebraic rearrangement chain** (lines 117–128):
   step-by-step equivalences between $F \ge 1 / \alpha$,
   $(n + 1) L_{n+1} \ge \frac{1}{\alpha}(L_1 + \cdots + L_n + L_{n+1})$,
   $(\alpha(n + 1) - 1) L_{n+1} \ge L_1 + \cdots + L_n$, and
   $(\alpha + \frac{\alpha - 1}{n}) L_{n+1} \ge \frac{L_1 + \cdots + L_n}{n}$, together with
   division by $\alpha(1 + \frac{1 - 1/\alpha}{n}) = \alpha + \frac{\alpha - 1}{n}$ when
   $\alpha > \frac{1}{n + 1}$.
3. **Corollary 1.1 and the BB-predictor** (lines 130–146):
   `calibrationSum`, `calibrationMean`, `calibrationRatio`, `bbMultiplier`, the sharp repaired
   probability bounds `measure_calibrationRatio_ge_bbMultiplier_le` (Equation (1)) and
   `measure_ge_bbMultiplier_mul_calibrationMean_le` (Equation (2)) for $\alpha > \frac{1}{n + 1}$,
   and a compiling counterexample (`counterexample_corollary_main_ineq_small_alpha`,
   `counterexample_bb_ineq_small_alpha`) showing that for $0 < \alpha < \frac{1}{n + 1}$ the
   multiplier $\frac{1}{\alpha}\left(1 + \frac{1 - 1/\alpha}{n}\right)^{-1}$ is strictly negative
   and the events in Equations (1)–(2) occur with probability $1 > \alpha$ for strictly positive
   exchangeable random variables (documented in `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2403_19082.empiricalMeanAll`
* `Papers.arxiv_2403_19082.eStatisticCoord`, `Papers.arxiv_2403_19082.eStatistic`
* `Papers.arxiv_2403_19082.identDistrib_eStatisticCoord`
* `Papers.arxiv_2403_19082.sum_eStatisticCoord_eq`
* `Papers.arxiv_2403_19082.integral_sum_eStatisticCoord`
* `Papers.arxiv_2403_19082.integral_eStatistic_eq_one`
* `Papers.arxiv_2403_19082.measure_eStatistic_ge_inv_le`
* `Papers.arxiv_2403_19082.theorem_main_result`
* `Papers.arxiv_2403_19082.calibrationSum`, `Papers.arxiv_2403_19082.calibrationMean`,
  `Papers.arxiv_2403_19082.calibrationRatio`, `Papers.arxiv_2403_19082.bbMultiplier`
* `Papers.arxiv_2403_19082.measure_calibrationRatio_ge_bbMultiplier_le`
* `Papers.arxiv_2403_19082.measure_ge_bbMultiplier_mul_calibrationMean_le`
* `Papers.arxiv_2403_19082.counterexample_corollary_main_ineq_small_alpha`
* `Papers.arxiv_2403_19082.counterexample_bb_ineq_small_alpha`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_19082

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

variable {Ω : Type*}

/-! ### 1. Deterministic Tuple E-Test Statistics and Sum Identities -/

section TupleEStatistic

/-- Empirical average $\frac{1}{n + 1}\sum_{j=1}^{n+1} x_j$ of a tuple `x : Fin (n + 1) → ℝ`. -/
def tupleEmpiricalMean {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ j : Fin (n + 1), x j) / ((n : ℝ) + 1)

theorem tupleEmpiricalMean_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    tupleEmpiricalMean x = (∑ j : Fin (n + 1), x j) / ((n : ℝ) + 1) :=
  rfl

/-- Normalized coordinate ratio
$$F_i(x) = \frac{x_i}{\left(\sum_{j=1}^{n+1} x_j\right) / (n + 1)}$$
on a tuple `x : Fin (n + 1) → ℝ` (Section 2, proof of Theorem 1, line 103). -/
def tupleEStatistic {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  x i / tupleEmpiricalMean x

theorem tupleEStatistic_def {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    tupleEStatistic x i = x i / ((∑ j : Fin (n + 1), x j) / ((n : ℝ) + 1)) :=
  rfl

@[simp]
theorem tupleEmpiricalMean_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    tupleEmpiricalMean (fun j => x (σ j)) = tupleEmpiricalMean x := by
  simp only [tupleEmpiricalMean, Equiv.sum_comp σ x]

@[simp]
theorem tupleEStatistic_comp_perm {n : ℕ} (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    tupleEStatistic (fun j => x (σ j)) i = tupleEStatistic x (σ i) := by
  simp [tupleEStatistic]

theorem tupleEStatistic_swap_last {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    tupleEStatistic (fun j => x (Equiv.swap i (Fin.last n) j)) (Fin.last n) =
      tupleEStatistic x i := by
  rw [tupleEStatistic_comp_perm, Equiv.swap_apply_right]

theorem tupleEmpiricalMean_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j : Fin (n + 1), 0 ≤ x j) :
    0 ≤ tupleEmpiricalMean x := by
  rw [tupleEmpiricalMean]
  exact div_nonneg (Finset.sum_nonneg fun j _ => hx j) (by positivity)

theorem tupleEmpiricalMean_pos {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hsum : 0 < ∑ j : Fin (n + 1), x j) :
    0 < tupleEmpiricalMean x := by
  rw [tupleEmpiricalMean]
  exact div_pos hsum (by positivity)

theorem tupleEStatistic_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j : Fin (n + 1), 0 ≤ x j) (i : Fin (n + 1)) :
    0 ≤ tupleEStatistic x i :=
  div_nonneg (hx i) (tupleEmpiricalMean_nonneg hx)

/-- For any non-negative tuple `x : Fin (n + 1) → ℝ`, every coordinate e-statistic satisfies
`tupleEStatistic x i ≤ n + 1`. -/
theorem tupleEStatistic_le {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j : Fin (n + 1), 0 ≤ x j) (i : Fin (n + 1)) :
    tupleEStatistic x i ≤ (n : ℝ) + 1 := by
  rw [tupleEStatistic, tupleEmpiricalMean]
  have hsum_nonneg : 0 ≤ ∑ j : Fin (n + 1), x j := Finset.sum_nonneg fun j _ => hx j
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · rw [← hzero, zero_div, div_zero]
    positivity
  · have hmean_pos : 0 < (∑ j : Fin (n + 1), x j) / ((n : ℝ) + 1) :=
      div_pos hpos (by positivity)
    rw [div_le_iff₀ hmean_pos, mul_div_cancel₀ _ (by positivity)]
    exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)

/-- Pointwise sum identity from the proof of Theorem 1 (Section 2, line 109):
whenever $\sum_{j=1}^{n+1} x_j \ne 0$,
$$F_1(x) + F_2(x) + \cdots + F_{n+1}(x) = n + 1.$$ -/
theorem sum_tupleEStatistic_eq {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hsum : ∑ j : Fin (n + 1), x j ≠ 0) :
    (∑ i : Fin (n + 1), tupleEStatistic x i) = (n : ℝ) + 1 := by
  simp only [tupleEStatistic, tupleEmpiricalMean, ← Finset.sum_div]
  rw [div_div_eq_mul_div, mul_div_right_comm, div_self hsum, one_mul]

/-- Unconditional upper bound $\sum_{i=1}^{n+1} F_i(x) \le n + 1$ for any tuple `x` with
non-negative total sum. -/
theorem sum_tupleEStatistic_le {n : ℕ} {x : Fin (n + 1) → ℝ} :
    (∑ i : Fin (n + 1), tupleEStatistic x i) ≤ (n : ℝ) + 1 := by
  by_cases h0 : ∑ j : Fin (n + 1), x j = 0
  · simp only [tupleEStatistic, tupleEmpiricalMean, h0, zero_div, div_zero,
      Finset.sum_const_zero]
    positivity
  · rw [sum_tupleEStatistic_eq h0]

theorem measurable_tupleEmpiricalMean {n : ℕ} :
    Measurable (tupleEmpiricalMean : (Fin (n + 1) → ℝ) → ℝ) := by
  unfold tupleEmpiricalMean
  exact (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j).div_const _

theorem measurable_tupleEStatistic {n : ℕ} (i : Fin (n + 1)) :
    Measurable fun x : Fin (n + 1) → ℝ => tupleEStatistic x i := by
  unfold tupleEStatistic
  exact (measurable_pi_apply i).div measurable_tupleEmpiricalMean

end TupleEStatistic

/-! ### 2. Process-Level E-Test Statistics and Theorem 1 -/

section MainTheorem

/-- Empirical average $\frac{1}{n + 1}\sum_{j=1}^{n+1} L_j(\omega)$ of the first $n + 1$
variables (Section 2, lines 91 and 103). -/
def empiricalMeanAll (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  tupleEmpiricalMean (prefixTuple L n ω)

theorem empiricalMeanAll_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalMeanAll L n ω = (∑ j : Fin (n + 1), L j.val ω) / ((n : ℝ) + 1) :=
  rfl

/-- Coordinate e-test statistics
$$F_i(\omega) = \frac{L_i(\omega)}{\left(\sum_{j=1}^{n+1} L_j(\omega)\right) / (n + 1)}$$
for $i \in \mathrm{Fin}(n + 1)$ (Section 2, proof of Theorem 1, line 103). -/
def eStatisticCoord (L : ℕ → Ω → ℝ) (n : ℕ) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  tupleEStatistic (prefixTuple L n ω) i

theorem eStatisticCoord_def (L : ℕ → Ω → ℝ) (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    eStatisticCoord L n i ω =
      L i.val ω / ((∑ j : Fin (n + 1), L j.val ω) / ((n : ℝ) + 1)) :=
  rfl

/-- The main conformal e-test statistic $F = F_{n+1}$ of Theorem 1 (`\label{main_result}`,
Section 2, line 91):
$$F(\omega) = \frac{L_{n+1}(\omega)}{\left(\sum_{j=1}^{n+1} L_j(\omega)\right) / (n + 1)}.$$ -/
def eStatistic (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  eStatisticCoord L n (Fin.last n) ω

theorem eStatistic_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    eStatistic L n ω =
      L n ω / ((∑ j : Fin (n + 1), L j.val ω) / ((n : ℝ) + 1)) :=
  rfl

@[simp]
theorem eStatisticCoord_last (L : ℕ → Ω → ℝ) (n : ℕ) :
    eStatisticCoord L n (Fin.last n) = eStatistic L n :=
  rfl

/-- Pointwise sum identity $F_1(\omega) + \cdots + F_{n+1}(\omega) = n + 1$ when
$\sum_{j=1}^{n+1} L_j(\omega) \ne 0$ (Section 2, proof of Theorem 1, line 109). -/
theorem sum_eStatisticCoord_eq (L : ℕ → Ω → ℝ) (n : ℕ) {ω : Ω}
    (hsum : ∑ j : Fin (n + 1), L j.val ω ≠ 0) :
    (∑ i : Fin (n + 1), eStatisticCoord L n i ω) = (n : ℝ) + 1 :=
  sum_tupleEStatistic_eq hsum

variable [MeasurableSpace Ω]

theorem aemeasurable_eStatisticCoord {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) (i : Fin (n + 1)) :
    AEMeasurable (eStatisticCoord L n i) μ :=
  (measurable_tupleEStatistic i).comp_aemeasurable (AEMeasurable.of_eval hmeas)

theorem aemeasurable_eStatistic {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ) :
    AEMeasurable (eStatistic L n) μ :=
  aemeasurable_eStatisticCoord hmeas (Fin.last n)

theorem eStatisticCoord_nonneg_ae {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) (i : Fin (n + 1)) :
    0 ≤ᵐ[μ] eStatisticCoord L n i := by
  filter_upwards [ae_all_iff.mpr hnonneg] with ω hω
  exact tupleEStatistic_nonneg hω i

theorem eStatistic_nonneg_ae {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) :
    0 ≤ᵐ[μ] eStatistic L n :=
  eStatisticCoord_nonneg_ae hnonneg (Fin.last n)

theorem eStatisticCoord_le_ae {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) (i : Fin (n + 1)) :
    ∀ᵐ ω ∂μ, eStatisticCoord L n i ω ≤ (n : ℝ) + 1 := by
  filter_upwards [ae_all_iff.mpr hnonneg] with ω hω
  exact tupleEStatistic_le hω i

/-- Because $0 \le F_i \le n + 1$ almost everywhere for non-negative random variables, every $F_i$
is automatically integrable on a finite measure space (no extra moment assumption is needed). -/
theorem integrable_eStatisticCoord {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) (i : Fin (n + 1)) :
    Integrable (eStatisticCoord L n i) μ := by
  refine Integrable.mono' (integrable_const ((n : ℝ) + 1))
    (aemeasurable_eStatisticCoord hmeas i).aestronglyMeasurable ?_
  filter_upwards [eStatisticCoord_nonneg_ae hnonneg i, eStatisticCoord_le_ae hnonneg i]
    with ω h0 hle
  rw [Real.norm_of_nonneg h0]
  exact hle

theorem integrable_eStatistic {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ}
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) :
    Integrable (eStatistic L n) μ :=
  integrable_eStatisticCoord hmeas hnonneg (Fin.last n)

/-- Under `ExchangeableAt μ L (n + 1)`, all normalized ratios $F_i$ ($i = 1, \ldots, n + 1$) are
identically distributed with $F = F_{n+1}$ (Section 2, proof of Theorem 1, lines 105–106). -/
theorem identDistrib_eStatisticCoord {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (i : Fin (n + 1)) :
    IdentDistrib (eStatisticCoord L n i) (eStatistic L n) μ μ := by
  have hperm := identDistrib_perm_of_exchangeableAt hL hmeas (Equiv.swap i (Fin.last n))
  have hcomp := hperm.comp (measurable_tupleEStatistic (Fin.last n))
  have hfst :
      ((fun x : Fin (n + 1) → ℝ => tupleEStatistic x (Fin.last n)) ∘
        fun ω (j : Fin (n + 1)) => L (Equiv.swap i (Fin.last n) j).val ω) =
        eStatisticCoord L n i := by
    funext ω
    exact tupleEStatistic_swap_last (prefixTuple L n ω) i
  have hsnd :
      ((fun x : Fin (n + 1) → ℝ => tupleEStatistic x (Fin.last n)) ∘ prefixTuple L n) =
        eStatistic L n :=
    rfl
  rwa [hfst, hsnd] at hcomp

/-- Under `ExchangeableAt μ L (n + 1)`, all random variables $F_i$ share the same expectation
$\mathbf{E}(F_i) = \mathbf{E}(F)$ (Section 2, proof of Theorem 1, line 106). -/
theorem integral_eStatisticCoord_eq {μ : Measure Ω} {L : ℕ → Ω → ℝ} {n : ℕ}
    (hL : ExchangeableAt μ L (n + 1)) (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (i : Fin (n + 1)) :
    ∫ ω, eStatisticCoord L n i ω ∂μ = ∫ ω, eStatistic L n ω ∂μ :=
  (identDistrib_eStatisticCoord hL hmeas i).integral_eq

/-- Expectation of the sum of $F_1, \ldots, F_{n+1}$ (Section 2, proof of Theorem 1, line 107):
$$\mathbf{E}(F_1 + F_2 + \cdots + F_{n+1}) = (n + 1) \times \mathbf{E}(F).$$ -/
theorem integral_sum_eStatisticCoord {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) :
    ∫ ω, (∑ i : Fin (n + 1), eStatisticCoord L n i ω) ∂μ =
      ((n : ℝ) + 1) * ∫ ω, eStatistic L n ω ∂μ := by
  rw [integral_finsetSum Finset.univ fun i _ => integrable_eStatisticCoord hmeas hnonneg i]
  simp [integral_eStatisticCoord_eq hL hmeas, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- Unconditional upper bound $\mathbf{E}(F) \le 1$ for any exchangeable non-negative random
variables $L_1, \ldots, L_{n+1}$ (even if $\sum_{j=1}^{n+1} L_j$ can vanish with positive
probability). -/
theorem integral_eStatistic_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) :
    ∫ ω, eStatistic L n ω ∂μ ≤ 1 := by
  have hint_le :
      ∫ ω, (∑ i : Fin (n + 1), eStatisticCoord L n i ω) ∂μ ≤ (n : ℝ) + 1 := by
    have hconst : ∫ _ : Ω, ((n : ℝ) + 1) ∂μ = (n : ℝ) + 1 := by simp
    rw [← hconst]
    exact integral_mono
      (integrable_finsetSum Finset.univ fun i _ => integrable_eStatisticCoord hmeas hnonneg i)
      (integrable_const ((n : ℝ) + 1)) fun ω => sum_tupleEStatistic_le
  rw [integral_sum_eStatisticCoord hL hmeas hnonneg] at hint_le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * ∫ ω, eStatistic L n ω ∂μ ≤ ((n : ℝ) + 1) * 1 := by
    linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- For any exchangeable non-negative random variables $L_1, \ldots, L_{n+1}$, $F$ is an e-test
statistic (`IsETestStatistic μ (eStatistic L n)`). -/
theorem isETestStatistic_eStatistic {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) :
    IsETestStatistic μ (eStatistic L n) where
  nonneg_ae := eStatistic_nonneg_ae hnonneg
  integrable := integrable_eStatistic hmeas hnonneg
  integral_le_one := integral_eStatistic_le_one hL hmeas hnonneg

/-- **Theorem 1, Part 1** (`\label{main_result}`, Section 2, lines 88–93 and 100–110):
Suppose $L_1, \ldots, L_{n+1}$ are exchangeable non-negative random variables with almost surely
positive total sum $\sum_{j=1}^{n+1} L_j > 0$. Then
$$\mathbf{E}(F) = 1.$$ -/
theorem integral_eStatistic_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val)
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), L j.val ω) :
    ∫ ω, eStatistic L n ω ∂μ = 1 := by
  have hsum_eq_ae :
      (fun ω => ∑ i : Fin (n + 1), eStatisticCoord L n i ω) =ᵐ[μ]
        fun _ => (n : ℝ) + 1 := by
    filter_upwards [hsum_pos] with ω hω
    exact sum_eStatisticCoord_eq L n (ne_of_gt hω)
  have hint_eq :
      ∫ ω, (∑ i : Fin (n + 1), eStatisticCoord L n i ω) ∂μ = (n : ℝ) + 1 := by
    rw [integral_congr_ae hsum_eq_ae]
    simp
  rw [integral_sum_eStatisticCoord hL hmeas hnonneg] at hint_eq
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (hint_eq.trans (mul_one ((n : ℝ) + 1)).symm)

/-- **Theorem 1, Part 2** (`\label{main_result}`, Section 2, lines 94–97 and 110–115):
Suppose $L_1, \ldots, L_{n+1}$ are exchangeable non-negative random variables. Then for any
$\alpha > 0$,
$$P\{F \ge 1 / \alpha\} \le \alpha.$$ -/
theorem measure_eStatistic_ge_inv_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | 1 / α ≤ eStatistic L n ω} ≤ α :=
  (isETestStatistic_eStatistic hL hmeas hnonneg).measure_ge_inv_le hα

/-- **Theorem 1** (`\label{main_result}`, Section 2, lines 88–98):
Combined statement of $\mathbf{E}(F) = 1$ and $P\{F \ge 1 / \alpha\} \le \alpha$ for all
$\alpha > 0$. -/
theorem theorem_main_result {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val)
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), L j.val ω) :
    ∫ ω, eStatistic L n ω ∂μ = 1 ∧
      ∀ ⦃α : ℝ⦄, 0 < α → μ.real {ω | 1 / α ≤ eStatistic L n ω} ≤ α :=
  ⟨integral_eStatistic_eq_one hL hmeas hnonneg hsum_pos,
    fun _ hα => measure_eStatistic_ge_inv_le hL hmeas hnonneg hα⟩

/-- Specialization of **Theorem 1** to an infinite exchangeable sequence
`TauCeti.Probability.Exchangeable μ L` of almost surely positive random variables. -/
theorem theorem_main_result_of_exchangeable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} (hL : Exchangeable μ L) (hmeas : ∀ i, AEMeasurable (L i) μ)
    (hpos : ∀ i, ∀ᵐ ω ∂μ, 0 < L i ω) (n : ℕ) :
    ∫ ω, eStatistic L n ω ∂μ = 1 ∧
      ∀ ⦃α : ℝ⦄, 0 < α → μ.real {ω | 1 / α ≤ eStatistic L n ω} ≤ α := by
  have hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val := by
    intro j
    filter_upwards [hpos j.val] with ω hω using le_of_lt hω
  have hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), L j.val ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ j : Fin (n + 1), 0 < L j.val ω :=
      ae_all_iff.mpr fun j => hpos j.val
    filter_upwards [hall] with ω hω
    exact Finset.sum_pos (fun j _ => hω j) Finset.univ_nonempty
  exact theorem_main_result (hL.exchangeableAt (n + 1)) (fun j => hmeas j.val) hnonneg hsum_pos

end MainTheorem

/-! ### 3. Algebraic Equivalences, Corollary 1.1, and the BB-Predictor -/

section CorollaryAndBBPredictor

/-- Sum of the first $n$ calibration variables $L_1 + \cdots + L_n$. -/
def calibrationSum (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin n, L j.val ω

theorem calibrationSum_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    calibrationSum L n ω = ∑ j : Fin n, L j.val ω :=
  rfl

/-- Calibration empirical mean $\frac{L_1 + \cdots + L_n}{n}$ (Section 2, lines 127, 134, 144). -/
def calibrationMean (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  calibrationSum L n ω / (n : ℝ)

theorem calibrationMean_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    calibrationMean L n ω = (∑ j : Fin n, L j.val ω) / (n : ℝ) :=
  rfl

/-- Ratio of the test variable $L_{n+1}$ to the calibration mean $\frac{L_1 + \cdots + L_n}{n}$
appearing in Corollary 1.1 (`\label{main_ineq}`, Section 2, line 134):
$$\frac{L_{n+1}}{(L_1 + \cdots + L_n) / n}.$$ -/
def calibrationRatio (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  L n ω / calibrationMean L n ω

theorem calibrationRatio_def (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    calibrationRatio L n ω = L n ω / ((∑ j : Fin n, L j.val ω) / (n : ℝ)) :=
  rfl

/-- The BB-predictor multiplier from Corollary 1.1 (`\label{main_ineq}`, line 135) and
Equation (2) (`\label{bb_ineq}`, line 144):
$$\frac{1}{\alpha}\left(\frac{1}{1 + \frac{1 - 1 / \alpha}{n}}\right).$$ -/
def bbMultiplier (n : ℕ) (α : ℝ) : ℝ :=
  (1 / α) * (1 / (1 + (1 - 1 / α) / (n : ℝ)))

theorem bbMultiplier_def (n : ℕ) (α : ℝ) :
    bbMultiplier n α = (1 / α) * (1 / (1 + (1 - 1 / α) / (n : ℝ))) :=
  rfl

/-- Splitting the full sum $\sum_{j=1}^{n+1} L_j$ into $(L_1 + \cdots + L_n) + L_{n+1}$. -/
theorem sum_fin_succ_eq_calibrationSum_add (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ j : Fin (n + 1), L j.val ω) = calibrationSum L n ω + L n ω := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-- For $n > 0$ and $\alpha \ne 0$, the reciprocal factor inside `bbMultiplier` satisfies
$$\alpha \cdot \left(1 + \frac{1 - 1/\alpha}{n}\right) = \alpha + \frac{\alpha - 1}{n}
  = \frac{\alpha(n + 1) - 1}{n},$$
and hence `bbMultiplier n α = (n : ℝ) / (α * ((n : ℝ) + 1) - 1)`. -/
theorem bbMultiplier_eq_div {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) :
    bbMultiplier n α = (n : ℝ) / (α * ((n : ℝ) + 1) - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [bbMultiplier]
  have hdenom :
      α * (1 + (1 - 1 / α) / (n : ℝ)) = (α * ((n : ℝ) + 1) - 1) / (n : ℝ) := by
    field_simp [hα, hn_ne]
    ring
  rw [one_div_mul_one_div, hdenom, one_div_div]

/-- For $n > 0$, `bbMultiplier n α` is strictly positive when $\alpha > \frac{1}{n + 1}$, and
strictly negative when $0 < \alpha < \frac{1}{n + 1}$. -/
theorem bbMultiplier_pos_of_inv_lt {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 1 / ((n : ℝ) + 1) < α) :
    0 < bbMultiplier n α := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  rw [bbMultiplier_eq_div hn hα_pos.ne']
  have hsub_pos : 0 < α * ((n : ℝ) + 1) - 1 := by
    have := (div_lt_iff₀ hn1_pos).mp hα
    linarith
  exact div_pos (Nat.cast_pos.mpr hn) hsub_pos

theorem bbMultiplier_neg_of_lt_inv {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / ((n : ℝ) + 1)) :
    bbMultiplier n α < 0 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [bbMultiplier_eq_div hn hα₀.ne']
  have hsub_neg : α * ((n : ℝ) + 1) - 1 < 0 := by
    have := (lt_div_iff₀ hn1_pos).mp hα₁
    linarith
  exact div_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hsub_neg

/-- First algebraic equivalence in Section 2 (line 119):
when $\sum_{j=1}^{n+1} L_j(\omega) > 0$, $F(\omega) \ge 1 / \alpha$ is equivalent to
$$(n + 1) L_{n+1}(\omega) \ge
  \frac{1}{\alpha}(L_1(\omega) + \cdots + L_n(\omega) + L_{n+1}(\omega)).$$ -/
theorem eStatistic_ge_inv_iff_mul_ge_sum (L : ℕ → Ω → ℝ) (n : ℕ) {ω : Ω}
    (hsum : 0 < ∑ j : Fin (n + 1), L j.val ω) (α : ℝ) :
    1 / α ≤ eStatistic L n ω ↔
      (1 / α) * (calibrationSum L n ω + L n ω) ≤ ((n : ℝ) + 1) * L n ω := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmean_pos : 0 < (∑ j : Fin (n + 1), L j.val ω) / ((n : ℝ) + 1) :=
    div_pos hsum hn1_pos
  rw [eStatistic_def, le_div_iff₀ hmean_pos, sum_fin_succ_eq_calibrationSum_add,
    mul_div_assoc', div_le_iff₀ hn1_pos, mul_comm (L n ω) ((n : ℝ) + 1)]

/-- Second algebraic equivalence in Section 2 (line 123):
for $\alpha > 0$,
$$(n + 1) L_{n+1} \ge \frac{1}{\alpha}(L_1 + \cdots + L_n + L_{n+1})
  \iff (\alpha(n + 1) - 1) L_{n+1} \ge L_1 + \cdots + L_n.$$ -/
theorem mul_ge_sum_iff_sub_mul_ge_calibrationSum (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {α : ℝ} (hα : 0 < α) :
    (1 / α) * (calibrationSum L n ω + L n ω) ≤ ((n : ℝ) + 1) * L n ω ↔
      calibrationSum L n ω ≤ (α * ((n : ℝ) + 1) - 1) * L n ω := by
  rw [one_div, inv_mul_le_iff₀ hα]
  constructor <;> intro h <;> linarith

/-- Third algebraic equivalence in Section 2 (line 127):
for $n > 0$,
$$(\alpha(n + 1) - 1) L_{n+1} \ge L_1 + \cdots + L_n
  \iff \left(\alpha + \frac{\alpha - 1}{n}\right) L_{n+1} \ge \frac{L_1 + \cdots + L_n}{n}.$$ -/
theorem sub_mul_ge_calibrationSum_iff_calibrationMean (L : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (α : ℝ) :
    calibrationSum L n ω ≤ (α * ((n : ℝ) + 1) - 1) * L n ω ↔
      calibrationMean L n ω ≤ (α + (α - 1) / (n : ℝ)) * L n ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [calibrationMean, div_le_iff₀ hn_pos]
  have hfactor :
      (α + (α - 1) / (n : ℝ)) * L n ω * (n : ℝ) = (α * ((n : ℝ) + 1) - 1) * L n ω := by
    field_simp [hn_ne]
    ring
  rw [hfactor]

/-- Fourth algebraic equivalence leading to the BB-predictor (`\label{bb_ineq}`, line 143):
for $n > 0$ and $\alpha > \frac{1}{n + 1}$ (so that $\alpha + \frac{\alpha - 1}{n} > 0$),
$$\left(\alpha + \frac{\alpha - 1}{n}\right) L_{n+1} \ge \frac{L_1 + \cdots + L_n}{n}
  \iff L_{n+1} \ge \frac{1}{\alpha}\left(\frac{1}{1 + \frac{1 - 1/\alpha}{n}}\right)
    \times \frac{L_1 + \cdots + L_n}{n}.$$ -/
theorem calibrationMean_le_iff_bbMultiplier_mul_le (L : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    calibrationMean L n ω ≤ (α + (α - 1) / (n : ℝ)) * L n ω ↔
      bbMultiplier n α * calibrationMean L n ω ≤ L n ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  have hsub_pos : 0 < α * ((n : ℝ) + 1) - 1 := by
    have := (div_lt_iff₀ hn1_pos).mp hα
    linarith
  have hcoef_eq : α + (α - 1) / (n : ℝ) = (α * ((n : ℝ) + 1) - 1) / (n : ℝ) := by
    field_simp [hn_ne]
    ring
  rw [bbMultiplier_eq_div hn hα_pos.ne', hcoef_eq, div_mul_eq_mul_div,
    le_div_iff₀ hn_pos, div_mul_eq_mul_div, div_le_iff₀ hsub_pos,
    mul_comm (L n ω), mul_comm (calibrationMean L n ω)]

/-- Pointwise implication from the BB-predictor event to $\{F \ge 1 / \alpha\}$ for all
non-negative variables when $n > 0$ and $\alpha > \frac{1}{n + 1}$: if
$L_{n+1}(\omega) \ge \mathrm{bbMultiplier}(n, \alpha) \cdot \mathrm{calibrationMean}(L, n, \omega)$
and $\sum_{j=1}^{n+1} L_j(\omega) > 0$, then $F(\omega) \ge 1 / \alpha$. -/
theorem one_div_le_eStatistic_of_bbMultiplier_mul_le (L : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    {ω : Ω} (hsum : 0 < ∑ j : Fin (n + 1), L j.val ω) {α : ℝ}
    (hα : 1 / ((n : ℝ) + 1) < α)
    (hbb : bbMultiplier n α * calibrationMean L n ω ≤ L n ω) :
    1 / α ≤ eStatistic L n ω := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  rw [eStatistic_ge_inv_iff_mul_ge_sum L n hsum α,
    mul_ge_sum_iff_sub_mul_ge_calibrationSum L n ω hα_pos,
    sub_mul_ge_calibrationSum_iff_calibrationMean L hn ω α,
    calibrationMean_le_iff_bbMultiplier_mul_le L hn ω hα]
  exact hbb

/-- When the calibration sum $L_1(\omega) + \cdots + L_n(\omega) > 0$, the ratio condition of
Corollary 1.1 is equivalent to the BB-predictor inequality
and hence to $F(\omega) \ge 1 / \alpha$ for $n > 0$ and $\alpha > \frac{1}{n + 1}$. -/
theorem bbMultiplier_le_calibrationRatio_iff_eStatistic (L : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    {ω : Ω} (hcal : 0 < calibrationSum L n ω) (hLn : 0 ≤ L n ω)
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    bbMultiplier n α ≤ calibrationRatio L n ω ↔ 1 / α ≤ eStatistic L n ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean_pos : 0 < calibrationMean L n ω := div_pos hcal hn_pos
  have hsum_pos : 0 < ∑ j : Fin (n + 1), L j.val ω := by
    rw [sum_fin_succ_eq_calibrationSum_add]
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  rw [calibrationRatio, le_div_iff₀ hmean_pos,
    ← calibrationMean_le_iff_bbMultiplier_mul_le L hn ω hα,
    ← sub_mul_ge_calibrationSum_iff_calibrationMean L hn ω α,
    ← mul_ge_sum_iff_sub_mul_ge_calibrationSum L n ω hα_pos,
    ← eStatistic_ge_inv_iff_mul_ge_sum L n hsum_pos α]

variable [MeasurableSpace Ω]

/-- **Corollary 1.1** (`\label{main_ineq}`, Section 2, Equation (1), lines 130–138, repaired with
$\alpha > \frac{1}{n + 1}$):
Suppose $L_1, \ldots, L_{n+1}$ are exchangeable non-negative random variables with $n > 0$. Then for
any $\alpha > \frac{1}{n + 1}$,
$$P\left\{\frac{L_{n+1}}{(L_1 + \cdots + L_n) / n} \ge
  \frac{1}{\alpha}\left(\frac{1}{1 + \frac{1 - 1/\alpha}{n}}\right)\right\} \le \alpha.$$ -/
theorem measure_calibrationRatio_ge_bbMultiplier_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val)
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    μ.real {ω | bbMultiplier n α ≤ calibrationRatio L n ω} ≤ α := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  have hbb_pos : 0 < bbMultiplier n α := bbMultiplier_pos_of_inv_lt hn hα
  have hae_sub :
      {ω | bbMultiplier n α ≤ calibrationRatio L n ω} ≤ᵐ[μ]
        {ω | 1 / α ≤ eStatistic L n ω} := by
    filter_upwards [ae_all_iff.mpr hnonneg] with ω hω hratio
    have hcal_nonneg : 0 ≤ calibrationSum L n ω :=
      Finset.sum_nonneg fun j _ => hω j.castSucc
    rcases eq_or_lt_of_le hcal_nonneg with hcal_zero | hcal_pos
    · exfalso
      have hzero : calibrationRatio L n ω = 0 := by
        rw [calibrationRatio, calibrationMean, ← hcal_zero, zero_div, div_zero]
      have hle : bbMultiplier n α ≤ calibrationRatio L n ω := hratio
      linarith
    · exact (bbMultiplier_le_calibrationRatio_iff_eStatistic L hn hcal_pos
        (hω (Fin.last n)) hα).mp hratio
  have hμ_le :
      μ {ω | bbMultiplier n α ≤ calibrationRatio L n ω} ≤
        μ {ω | 1 / α ≤ eStatistic L n ω} :=
    measure_mono_ae hae_sub
  have hreal_le :
      μ.real {ω | bbMultiplier n α ≤ calibrationRatio L n ω} ≤
        μ.real {ω | 1 / α ≤ eStatistic L n ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) hμ_le
  exact hreal_le.trans (measure_eStatistic_ge_inv_le hL hmeas hnonneg hα_pos)

/-- **BB-predictor probability bound** (`\label{bb_ineq}`, Section 2, Equation (2), lines 140–146,
repaired with $\alpha > \frac{1}{n + 1}$):
Suppose $L_1, \ldots, L_{n+1}$ are exchangeable non-negative random variables with $n > 0$ and
almost surely positive total sum $\sum_{j=1}^{n+1} L_j > 0$. Then for any
$\alpha > \frac{1}{n + 1}$,
$$P\left\{L_{n+1} \ge \frac{1}{\alpha}\left(\frac{1}{1 + \frac{1 - 1/\alpha}{n}}\right)
  \times \frac{L_1 + \cdots + L_n}{n}\right\} \le \alpha.$$ -/
theorem measure_ge_bbMultiplier_mul_calibrationMean_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val)
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), L j.val ω)
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    μ.real {ω | bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤ α := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  have hae_sub :
      {ω | bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤ᵐ[μ]
        {ω | 1 / α ≤ eStatistic L n ω} := by
    filter_upwards [hsum_pos] with ω hω hbb
    exact one_div_le_eStatistic_of_bbMultiplier_mul_le L hn hω hα hbb
  have hreal_le :
      μ.real {ω | bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤
        μ.real {ω | 1 / α ≤ eStatistic L n ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
  exact hreal_le.trans (measure_eStatistic_ge_inv_le hL hmeas hnonneg hα_pos)

/-- If $L_{n+1} > 0$ almost surely (or if the BB-predictor inequality is strict on $\{L = 0\}$), the
BB-predictor bound holds even without assuming $\sum_{j=1}^{n+1} L_j > 0$ a.e. -/
theorem measure_pos_and_ge_bbMultiplier_mul_calibrationMean_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hL : ExchangeableAt μ L (n + 1))
    (hmeas : ∀ j : Fin (n + 1), AEMeasurable (L j.val) μ)
    (hnonneg : ∀ j : Fin (n + 1), 0 ≤ᵐ[μ] L j.val)
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    μ.real {ω | 0 < L n ω ∧ bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤ α := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos one_pos hn1_pos) hα
  have hae_sub :
      {ω | 0 < L n ω ∧ bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤ᵐ[μ]
        {ω | 1 / α ≤ eStatistic L n ω} := by
    filter_upwards [ae_all_iff.mpr hnonneg] with ω hω ⟨hLn_pos, hbb⟩
    have hcal_nonneg : 0 ≤ calibrationSum L n ω :=
      Finset.sum_nonneg fun j _ => hω j.castSucc
    have hsum_pos : 0 < ∑ j : Fin (n + 1), L j.val ω := by
      rw [sum_fin_succ_eq_calibrationSum_add]
      linarith
    exact one_div_le_eStatistic_of_bbMultiplier_mul_le L hn hsum_pos hα hbb
  have hreal_le :
      μ.real {ω | 0 < L n ω ∧ bbMultiplier n α * calibrationMean L n ω ≤ L n ω} ≤
        μ.real {ω | 1 / α ≤ eStatistic L n ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
  exact hreal_le.trans (measure_eStatistic_ge_inv_le hL hmeas hnonneg hα_pos)

/-! ### 4. Sharpness of $\alpha > \frac{1}{n + 1}$ and Counterexample -/

/-- General regime analysis for $0 < \alpha < \frac{1}{n + 1}$: for any probability space and any
almost-everywhere positive random variables $L_1, \ldots, L_{n+1} > 0$ with $n > 0$,
`bbMultiplier n α < 0`, so both events in Corollary 1.1 and Equation (2) occur with probability
$1 > \alpha$. -/
theorem measure_calibrationRatio_ge_bbMultiplier_eq_one_of_lt_inv
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hpos : ∀ j : Fin (n + 1), ∀ᵐ ω ∂μ, 0 < L j.val ω)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / ((n : ℝ) + 1)) :
    μ.real {ω | bbMultiplier n α ≤ calibrationRatio L n ω} = 1 ∧
      ¬ (μ.real {ω | bbMultiplier n α ≤ calibrationRatio L n ω} ≤ α) := by
  have hbb_neg : bbMultiplier n α < 0 := bbMultiplier_neg_of_lt_inv hn hα₀ hα₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hae_univ :
      ∀ᵐ ω ∂μ, ω ∈ {ω | bbMultiplier n α ≤ calibrationRatio L n ω} := by
    filter_upwards [ae_all_iff.mpr hpos] with ω hω
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hcal_pos : 0 < calibrationSum L n ω :=
      Finset.sum_pos (fun j _ => hω j.castSucc) Finset.univ_nonempty
    have hratio_pos : 0 < calibrationRatio L n ω :=
      div_pos (hω (Fin.last n)) (div_pos hcal_pos hn_pos)
    exact le_of_lt (hbb_neg.trans hratio_pos)
  have hμ_one : μ.real {ω | bbMultiplier n α ≤ calibrationRatio L n ω} = 1 := by
    have hμ_eq : μ {ω | bbMultiplier n α ≤ calibrationRatio L n ω} = μ Set.univ :=
      measure_congr (ae_eq_univ.mpr hae_univ)
    rw [Measure.real, hμ_eq, measure_univ, ENNReal.toReal_one]
  have hα_lt_one : α < 1 := by
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le hα₁ this
  refine ⟨hμ_one, ?_⟩
  rw [hμ_one]
  exact not_le_of_gt hα_lt_one

/-- Concrete compiling counterexample to the unrestricted `0 < α` quantifier in Corollary 1.1
(`\label{main_ineq}`, Section 2, lines 130–138) on a genuine probability space with strictly
positive exchangeable random variables ($n = 1$, $\alpha = 1 / 4 < 1 / 2$, $L_i = 1 > 0$).
See `README.md#formalization-notes`. -/
theorem counterexample_corollary_main_ineq_small_alpha :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (L : ℕ → Unit → ℝ),
      Exchangeable μ L ∧
      (∀ i, Measurable (L i)) ∧
      (∀ i ω, 0 < L i ω) ∧
      ∃ α : ℝ, 0 < α ∧
        ¬ (μ.real {ω | bbMultiplier 1 α ≤ calibrationRatio L 1 ω} ≤ α) := by
  refine ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure, fun _ _ => 1, ?_, ?_, ?_,
    (1 : ℝ) / 4, by norm_num, ?_⟩
  · intro m σ
    simp [blockLaw_def, prefixLaw_def]
  · intro _
    exact measurable_const
  · intro _ _
    exact zero_lt_one
  · have : IsProbabilityMeasure (Measure.dirac ()) := Measure.dirac.isProbabilityMeasure
    exact (measure_calibrationRatio_ge_bbMultiplier_eq_one_of_lt_inv
      (μ := Measure.dirac ()) (L := fun _ _ => (1 : ℝ)) (n := 1) Nat.one_pos
      (fun _ => Filter.Eventually.of_forall fun _ => zero_lt_one)
      (α := (1 : ℝ) / 4) (by norm_num) (by norm_num)).2

/-- Concrete compiling counterexample to the unrestricted `0 < α` quantifier in the BB-predictor
bound (`\label{bb_ineq}`, Section 2, lines 142–146) when $0 < \alpha < \frac{1}{n + 1}$.
See `README.md#formalization-notes`. -/
theorem counterexample_bb_ineq_small_alpha :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (L : ℕ → Unit → ℝ),
      Exchangeable μ L ∧
      (∀ i, Measurable (L i)) ∧
      (∀ i ω, 0 < L i ω) ∧
      ∃ α : ℝ, 0 < α ∧
        ¬ (μ.real {ω | bbMultiplier 1 α * calibrationMean L 1 ω ≤ L 1 ω} ≤ α) := by
  refine ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure, fun _ _ => 1, ?_, ?_, ?_,
    (1 : ℝ) / 4, by norm_num, ?_⟩
  · intro m σ
    simp [blockLaw_def, prefixLaw_def]
  · intro _
    exact measurable_const
  · intro _ _
    exact zero_lt_one
  · have : IsProbabilityMeasure (Measure.dirac ()) := Measure.dirac.isProbabilityMeasure
    have hset :
        {ω : Unit | bbMultiplier 1 ((1 : ℝ) / 4) *
          calibrationMean (fun _ _ => (1 : ℝ)) 1 ω ≤ (1 : ℝ)} = Set.univ := by
      ext ω
      simp [bbMultiplier, calibrationMean, calibrationSum]
      norm_num
    rw [hset, Measure.real, measure_univ, ENNReal.toReal_one]
    norm_num

end CorollaryAndBBPredictor

end Papers.arxiv_2403_19082

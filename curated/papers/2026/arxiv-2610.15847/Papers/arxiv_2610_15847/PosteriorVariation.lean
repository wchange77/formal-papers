module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2610_15847.Generalization

import Mathlib.Analysis.Convex.Jensen
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Nonuniform Coordinate Budgets, Majorization, and Posterior-Variation Guarantees

This module formalizes the block-to-individual Jensen reduction, nonuniform coordinate budgets,
doubly-stochastic majorization ordering of individual-sample certificates, and posterior-variation
($\ell_1$ and $\chi^2$) generalization bounds (Corollary 1) for both general standard Borel
hypothesis spaces $\mathcal{W}$ (via `ProbabilityTheory.condDistrib`) and finite discrete spaces
from Sections IV–V and Appendices F, G, and L of Amirreza Zamani, Parastoo Sadeghi, and Mikael
Skoglund, *"Residual-Information Generalization Bounds Under Selective Privacy: Extended Version"*
(`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `monotone_sqrt_residualInfoCert`, `concaveOn_Ici_sqrt_residualInfoCert`,
  `sum_sqrt_residualInfoCert_le_of_doublyStochastic`, `sum_sqrt_residualInfoCert_le_of_sum_le`,
  `individual_bound_le_main_bound`, `deterministicIndividualBound`,
  `deterministicIndividualBound_le_sqrt_sum`, `deterministicIndividualBound_const`,
  `deterministicIndividualBound_active_subset`: concavity, majorization, and nonuniform budgets.
- `posSupportFinset`, `minPosMass`, `tvDist_eq_sum_abs_real`, `chiSqDiv_eq_ofReal_sum_of_ac`,
  `chiSqDiv_ne_top_of_ac`, `toReal_chiSqDiv_eq_sum_of_ac`, `toReal_klDiv_eq_discreteKLDiv`,
  `toReal_klDiv_le_toReal_chiSqDiv`, `discreteKLDiv_le_toReal_chiSqDiv`,
  `chiSqDiv_le_ofReal_sq_tvDist_div_minPosMass`, `toReal_chiSqDiv_le_sq_tvDist_div_minPosMass`,
  `discreteKLDiv_le_sq_tvDist_div_minPosMass`, `toReal_klDiv_le_sq_tvDist_div_minPosMass`:
  finite-alphabet bridges and divergence bounds for canonical `MeasureTheory.tvDist`,
  `InformationTheory.chiSqDiv`, and $p_{\min}$.
- `toReal_mutualInfoRV_le_div_minPosMass_of_condDistrib_l1`, `cor_tv_gen_le`,
  `cor_tv_gen_le_deterministic_uniform`: general standard Borel Corollary 1 via `condDistrib` and
  `MeasureTheory.tvDist`.
- `posteriorMeasure`, `toReal_mutualInfoRV_eq_sum_posterior_discreteKLDiv`,
  `toReal_mutualInfoRV_le_div_minPosMass_of_posterior_l1`, `cor_tv_gen_le_discrete`,
  `cor_tv_gen_le_deterministic_uniform_discrete`: finite-$W$ discrete posterior API and Corollary 1.

## Source correspondence

- `\label{eq:block-individual}`, `\label{eq:app-m-active}`:
  `concaveOn_Ici_sqrt_residualInfoCert`, `sum_sqrt_residualInfoCert_le_of_doublyStochastic`,
  `sum_sqrt_residualInfoCert_le_of_sum_le`, `individual_bound_le_main_bound`,
  `deterministicIndividualBound`, `deterministicIndividualBound_le_sqrt_sum`,
  `deterministicIndividualBound_const`, `deterministicIndividualBound_active_subset`.
- `\label{eq:tv-condition}`, `\label{eq:app-tv-rate}`:
  `minPosMass`, `tvDist_eq_sum_abs_real`, `toReal_chiSqDiv_eq_sum_of_ac`,
  `discreteKLDiv_le_toReal_chiSqDiv`, `toReal_chiSqDiv_le_sq_tvDist_div_minPosMass`,
  `toReal_klDiv_le_sq_tvDist_div_minPosMass`,
  `toReal_mutualInfoRV_le_div_minPosMass_of_condDistrib_l1`, `cor_tv_gen_le`,
  `cor_tv_gen_le_deterministic_uniform`, `posteriorMeasure`, `cor_tv_gen_le_discrete`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

section JensenAndNonuniformBudgets
variable {Ω W X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- The square-root residual-information certificate $u \mapsto \sqrt{\mathsf{h}_u(P_{XY})}$ is
nondecreasing on $\mathbb{R}$. -/
theorem monotone_sqrt_residualInfoCert (P_XY : Measure (X × Y)) :
    Monotone (fun u ↦ Real.sqrt (residualInfoCert P_XY u)) :=
  fun _ _ hxy ↦ Real.sqrt_le_sqrt (monotone_residualInfoCert P_XY hxy)

/-- The random-variable square-root residual-information certificate
$u \mapsto \sqrt{\mathsf{h}_u(X, Y)}$ is nondecreasing on $\mathbb{R}$. -/
theorem monotone_sqrt_residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) :
    Monotone (fun u ↦ Real.sqrt (residualInfoCertRV X_rv Y_rv P u)) :=
  fun _ _ hxy ↦ Real.sqrt_le_sqrt (monotone_residualInfoCertRV X_rv Y_rv P hxy)

private lemma concaveOn_Ici_sqrt_of_concaveOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hnn : ∀ u, 0 ≤ u → 0 ≤ f u) : ConcaveOn ℝ (Set.Ici 0) (fun u ↦ Real.sqrt (f u)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconc := hf.2 (x := x) trivial (y := y) trivial ha hb hab
  simp only [smul_eq_mul] at hconc
  refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_le_sqrt hconc)
  have h1 : 0 ≤ a * b * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 := by positivity
  have hid : (a + b) * (a * Real.sqrt (f x) ^ 2 + b * Real.sqrt (f y) ^ 2) =
      (a * Real.sqrt (f x) + b * Real.sqrt (f y)) ^ 2 +
        a * b * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 := by ring
  rw [hab, one_mul, Real.sq_sqrt (hnn x hx), Real.sq_sqrt (hnn y hy)] at hid; linarith

/-- The square-root residual-information certificate $u \mapsto \sqrt{\mathsf{h}_u(P_{XY})}$ is
concave on $[0, \infty)$. -/
theorem concaveOn_Ici_sqrt_residualInfoCert [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] :
    ConcaveOn ℝ (Set.Ici 0) (fun u ↦ Real.sqrt (residualInfoCert P_XY u)) :=
  concaveOn_Ici_sqrt_of_concaveOn (concaveOn_residualInfoCert P_XY)
    fun _ hu ↦ residualInfoCert_nonneg P_XY hu

/-- The random-variable square-root residual-information certificate
$u \mapsto \sqrt{\mathsf{h}_u(X, Y)}$ is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_sqrt_residualInfoCertRV [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ConcaveOn ℝ (Set.Ici 0) (fun u ↦ Real.sqrt (residualInfoCertRV X_rv Y_rv P u)) :=
  concaveOn_Ici_sqrt_of_concaveOn (concaveOn_residualInfoCertRV X_rv Y_rv P)
    fun _ hu ↦ residualInfoCertRV_nonneg X_rv Y_rv P hu

private lemma avg_sqrt_le_sqrt_avg {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (f i) ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, f i) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (∑ i : Fin n, Real.sqrt (f i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, f i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
      (fun i ↦ Real.sqrt (f i))
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul] at h
    rwa [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hf i)] at h
  refine (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (inv_nonneg.mpr hn_pos.le)).trans_eq
    ?_
  conv_lhs => rw [← Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; have := hn_pos.ne'; field_simp

/-- Doubly-stochastic majorization ordering for individual-sample certificates: making a
nonnegative coordinate budget vector $\epsilon \in \mathbb{R}_{\ge 0}^n$ more uniform via any
doubly-stochastic matrix $D$ cannot decrease
$\sum_{i=1}^n \sqrt{2\sigma^2 \mathsf{h}_{\epsilon_i}(P_{XY})}$. -/
theorem sum_sqrt_residualInfoCert_le_of_doublyStochastic [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {n : ℕ} (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY]
    (σSq : ℝ≥0) {D : Fin n → Fin n → ℝ} {ε : Fin n → ℝ}
    (hD_nn : ∀ i j : Fin n, 0 ≤ D i j) (hD_row : ∀ i : Fin n, ∑ j : Fin n, D i j = 1)
    (hD_col : ∀ j : Fin n, ∑ i : Fin n, D i j = 1) (hε : ∀ j : Fin n, 0 ≤ ε j) :
    ∑ j : Fin n, Real.sqrt (2 * (σSq : ℝ) * residualInfoCert P_XY (ε j)) ≤
      ∑ i : Fin n, Real.sqrt (2 * (σSq : ℝ) *
        residualInfoCert P_XY (∑ j : Fin n, D i j * ε j)) := by
  have hconc := concaveOn_Ici_sqrt_residualInfoCert P_XY
  have hbase : ∑ j : Fin n, Real.sqrt (residualInfoCert P_XY (ε j)) ≤
      ∑ i : Fin n, Real.sqrt (residualInfoCert P_XY (∑ j : Fin n, D i j * ε j)) := by
    calc ∑ j : Fin n, Real.sqrt (residualInfoCert P_XY (ε j))
        = ∑ j : Fin n, (∑ i : Fin n, D i j) * Real.sqrt (residualInfoCert P_XY (ε j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hD_col j, one_mul]
      _ = ∑ j : Fin n, ∑ i : Fin n, D i j * Real.sqrt (residualInfoCert P_XY (ε j)) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, D i j * Real.sqrt (residualInfoCert P_XY (ε j)) :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin n, Real.sqrt (residualInfoCert P_XY (∑ j : Fin n, D i j * ε j)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [smul_eq_mul] using
              hconc.le_map_sum (fun j _ ↦ hD_nn i j) (hD_row i) (fun j _ ↦ hε j)
  have hmul := mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg (2 * (σSq : ℝ)))
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  simpa only [← Real.sqrt_mul (by positivity : 0 ≤ 2 * (σSq : ℝ))] using hmul

/-- Jensen reduction for the residual-information certificate: for $n > 0$ and nonnegative
coordinate budgets $\epsilon_1, \ldots, \epsilon_n \ge 0$ with $\sum_{i=1}^n \epsilon_i \le
\epsilon_n$,
$\frac{1}{n} \sum_{i=1}^n \sqrt{2\sigma^2 \mathsf{h}_{\epsilon_i}(P_{XY})} \le
\sqrt{2\sigma^2 \mathsf{h}_{\epsilon_n / n}(P_{XY})}$. -/
theorem sum_sqrt_residualInfoCert_le_of_sum_le [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {n : ℕ} (hn : 0 < n) (P_XY : Measure (X × Y))
    [IsProbabilityMeasure P_XY] (σSq : ℝ≥0) {ε : Fin n → ℝ} {ε_n : ℝ}
    (hε : ∀ i : Fin n, 0 ≤ ε i) (hsum : ∑ i : Fin n, ε i ≤ ε_n) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 * (σSq : ℝ) * residualInfoCert P_XY (ε i)) ≤
      Real.sqrt (2 * (σSq : ℝ) * residualInfoCert P_XY (ε_n / (n : ℝ))) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hmaj := sum_sqrt_residualInfoCert_le_of_doublyStochastic P_XY σSq
    (D := fun _ _ : Fin n ↦ (n : ℝ)⁻¹) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (fun _ ↦ h1) (fun _ ↦ h1) hε
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hmaj
  have hmul := mul_le_mul_of_nonneg_left hmaj (inv_nonneg.mpr hn_pos.le)
  rw [inv_mul_cancel_left₀ hn_pos.ne'] at hmul
  refine hmul.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (monotone_residualInfoCert P_XY ?_) (by positivity)))
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)

/-- Block-to-individual comparison: for any standard Borel learner $W$ under mutually independent
private coordinates $X_1, \ldots, X_n$ and block selective privacy $I(W; X^n) \le \epsilon_n$, the
individual-sample certificate with coordinate leakages $\epsilon_i = I(W; X_i)$ never exceeds the
block certificate $\sqrt{2\sigma^2 \min\{H(Y), H(Y \mid X) + \epsilon_n / n\}}$. -/
theorem individual_bound_le_main_bound
    [MeasurableSpace W] [StandardBorelSpace W]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X}
    {P : Measure Ω} [IsProbabilityMeasure P] (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY]
    (σSq : ℝ≥0) {ε_n : ℝ} (hW : AEMeasurable W_rv P) (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P)
    (hindep : ProbabilityTheory.iIndepFun X_seq P)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.sqrt (2 * (σSq : ℝ) *
          min (shannonEntropyReal P_XY.snd)
            (condEntropyReal (P_XY.map Prod.swap) + (mutualInfoRV W_rv (X_seq i) P).toReal)) ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) := by
  simp_rw [← residualInfoCert_def]
  exact sum_sqrt_residualInfoCert_le_of_sum_le hn P_XY σSq (fun _ ↦ ENNReal.toReal_nonneg)
    ((sum_toReal_mutualInfoRV_le_block hW hX hindep).trans hpriv.toReal_le)

/-- Unsaturated deterministic individual-sample generalization certificate
$B_{\mathrm{ind}}(\epsilon_1, \ldots, \epsilon_n) = \frac{\sqrt{2\sigma^2}}{n} \sum_{i=1}^n
\sqrt{\epsilon_i}$. -/
def deterministicIndividualBound {n : ℕ} (σSq : ℝ≥0) (ε : Fin n → ℝ) : ℝ :=
  Real.sqrt (2 * (σSq : ℝ)) / (n : ℝ) * ∑ i : Fin n, Real.sqrt (ε i)

/-- Definitional unfolding of `deterministicIndividualBound`. -/
theorem deterministicIndividualBound_def {n : ℕ} (σSq : ℝ≥0) (ε : Fin n → ℝ) :
    deterministicIndividualBound σSq ε =
      Real.sqrt (2 * (σSq : ℝ)) / (n : ℝ) * ∑ i : Fin n, Real.sqrt (ε i) := by
  unfold deterministicIndividualBound; rfl

/-- In the deterministic regime $H(Y \mid X) = 0$ with $0 \le \epsilon_i \le H(Y)$ for every $i$,
the coordinatewise selective-privacy certificate reduces to `deterministicIndividualBound`. -/
theorem individual_bound_eq_deterministicIndividualBound {n : ℕ} (P_XY : Measure (X × Y))
    (σSq : ℝ≥0) (ε : Fin n → ℝ) (hdet : condEntropyReal (P_XY.map Prod.swap) = 0)
    (hε_le : ∀ i : Fin n, ε i ≤ shannonEntropyReal P_XY.snd) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.sqrt (2 * (σSq : ℝ) *
          min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + ε i)) =
      deterministicIndividualBound σSq ε := by
  rw [deterministicIndividualBound_def, div_eq_mul_inv, mul_comm (Real.sqrt (2 * (σSq : ℝ))),
    mul_assoc, Finset.mul_sum Finset.univ (fun i : Fin n ↦ Real.sqrt (ε i))]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [hdet, zero_add, min_eq_right (hε_le i), Real.sqrt_mul (by positivity)])

/-- Cauchy–Schwarz upper bound for `deterministicIndividualBound`: for $n > 0$ and $\epsilon_i \ge
0$, $B_{\mathrm{ind}}(\epsilon_1, \ldots, \epsilon_n) \le \sqrt{2\sigma^2 (\sum_i \epsilon_i) /
n}$. -/
theorem deterministicIndividualBound_le_sqrt_sum {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0)
    {ε : Fin n → ℝ} (hε : ∀ i : Fin n, 0 ≤ ε i) :
    deterministicIndividualBound σSq ε ≤
      Real.sqrt (2 * (σSq : ℝ) * (∑ i : Fin n, ε i) / (n : ℝ)) := by
  rw [deterministicIndividualBound_def, div_eq_mul_inv, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (avg_sqrt_le_sqrt_avg hn ε hε) (Real.sqrt_nonneg _)).trans_eq
    ?_
  rw [← Real.sqrt_mul (by positivity), ← div_eq_inv_mul, mul_div_assoc]

/-- Fixed-total Cauchy–Schwarz upper bound for `deterministicIndividualBound`: for $n > 0$,
$\epsilon_i \ge 0$, and total certified leakage $\sum_{i=1}^n \epsilon_i = E$,
$B_{\mathrm{ind}}(\epsilon_1, \ldots, \epsilon_n) \le \sqrt{2\sigma^2 E / n}$. -/
theorem deterministicIndividualBound_le_sqrt_of_sum_eq {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0)
    {ε : Fin n → ℝ} {E : ℝ} (hε : ∀ i : Fin n, 0 ≤ ε i) (hsum : ∑ i : Fin n, ε i = E) :
    deterministicIndividualBound σSq ε ≤ Real.sqrt (2 * (σSq : ℝ) * E / (n : ℝ)) :=
  hsum ▸ deterministicIndividualBound_le_sqrt_sum hn σSq hε

/-- Under a uniform coordinate budget $\epsilon_i = E / n$ ($n > 0$),
`deterministicIndividualBound` equals the Cauchy–Schwarz expression
$\sqrt{2\sigma^2 E / n}$. -/
theorem deterministicIndividualBound_const {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0) (E : ℝ) :
    deterministicIndividualBound σSq (fun _ : Fin n ↦ E / (n : ℝ)) =
      Real.sqrt (2 * (σSq : ℝ) * E / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [deterministicIndividualBound_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hn_ne,
    ← Real.sqrt_mul (by positivity), mul_div_assoc]

/-- Concentrated $m$-active record formula: when a total budget $E$ is distributed evenly across a
subset $S \subseteq \mathrm{Fin}\; n$ of cardinality $m = |S|$ (with $\epsilon_i = E / m$ for
$i \in S$ and $0$ otherwise),
$B_{\mathrm{ind}}(\epsilon) = \sqrt{2\sigma^2 m E} / n$. -/
theorem deterministicIndividualBound_active_subset {n : ℕ} (σSq : ℝ≥0) (S : Finset (Fin n))
    (E : ℝ) :
    deterministicIndividualBound σSq (fun i : Fin n ↦ if i ∈ S then E / (S.card : ℝ) else 0) =
      Real.sqrt (2 * (σSq : ℝ) * (S.card : ℝ) * E) / (n : ℝ) := by
  rw [deterministicIndividualBound_def]
  have hsum : (∑ i : Fin n, Real.sqrt (if i ∈ S then E / (S.card : ℝ) else 0)) =
      (S.card : ℝ) * Real.sqrt (E / (S.card : ℝ)) := by
    calc (∑ i : Fin n, Real.sqrt (if i ∈ S then E / (S.card : ℝ) else 0))
        = ∑ i : Fin n, if i ∈ S then Real.sqrt (E / (S.card : ℝ)) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      _ = ∑ i ∈ S, Real.sqrt (E / (S.card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = (S.card : ℝ) * Real.sqrt (E / (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_mul_eq_mul_div]; congr 1
  rcases eq_or_ne S.card 0 with h0 | hne
  · simp [h0]
  · have hm_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hm_ne : (S.card : ℝ) ≠ 0 := hm_pos.ne'
    rw [show (S.card : ℝ) * Real.sqrt (E / (S.card : ℝ)) =
        Real.sqrt ((S.card : ℝ) ^ 2) * Real.sqrt (E / (S.card : ℝ)) by rw [Real.sqrt_sq hm_pos.le],
      ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp

end JensenAndNonuniformBudgets

section PosteriorVariation
variable {Ω W X Y : Type*} [MeasurableSpace Ω]

section FiniteAC
variable [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a finite measurable singleton space $X$, absolute continuity $P \ll Q$ for finite measures
is equivalent to pointwise singleton dominance $\forall x, Q(\{x\}) = 0 \to P(\{x\}) = 0$. -/
theorem absolutelyContinuous_iff_forall_real_singleton (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : P ≪ Q ↔ ∀ x : X, Q.real {x} = 0 → P.real {x} = 0 := by
  refine ⟨fun hac x hQx ↦ ?_, fun hac ↦ Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_⟩
  · have hQx0 : Q {x} = 0 :=
      ((ENNReal.toReal_eq_zero_iff (Q {x})).1 hQx).resolve_right (measure_ne_top Q _)
    simp [Measure.real, hac hQx0]
  · rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hQx : Q {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hx)) hQs
    exact ((ENNReal.toReal_eq_zero_iff (P {x})).1
      (hac x (by simp [Measure.real, hQx]))).resolve_right (measure_ne_top P _)

end FiniteAC

section FiniteDivergence
variable [Fintype X] [MeasurableSpace X]

/-- Support finset $\{x \in X \mid Q(\{x\}) > 0\}$ of a measure $Q$ on a finite space $X$. -/
def posSupportFinset (Q : Measure X) : Finset X :=
  by classical exact Finset.univ.filter (fun x ↦ 0 < Q.real {x})

/-- Definitional unfolding of `posSupportFinset`. -/
theorem posSupportFinset_def (Q : Measure X) :
    posSupportFinset Q = by classical exact Finset.univ.filter (fun x ↦ 0 < Q.real {x}) := by
  unfold posSupportFinset; rfl

/-- Membership characterization for `posSupportFinset`. -/
@[simp, grind =]
theorem mem_posSupportFinset_iff (Q : Measure X) (x : X) :
    x ∈ posSupportFinset Q ↔ 0 < Q.real {x} := by classical rw [posSupportFinset_def]; simp

/-- Minimum positive prior mass $p_{\min}(Q) = \min_{x : Q(x) > 0} Q(x)$ of a measure $Q$ on a
finite space $X$ (taking the value $0$ if $Q$ has empty positive support). -/
def minPosMass (Q : Measure X) : ℝ :=
  if h : (posSupportFinset Q).Nonempty then (posSupportFinset Q).inf' h (fun x ↦ Q.real {x}) else 0

/-- Definitional unfolding of `minPosMass`. -/
theorem minPosMass_def (Q : Measure X) :
    minPosMass Q = if h : (posSupportFinset Q).Nonempty then
      (posSupportFinset Q).inf' h (fun x ↦ Q.real {x}) else 0 := by unfold minPosMass; rfl

/-- The minimum positive mass `minPosMass Q` is always nonnegative. -/
theorem minPosMass_nonneg (Q : Measure X) : 0 ≤ minPosMass Q := by
  rw [minPosMass_def]; split_ifs with hne
  · exact (Finset.le_inf'_iff _ _).2 fun _ _ ↦ measureReal_nonneg
  · exact le_rfl

/-- For every $x \in X$ with $Q(\{x\}) > 0$, `minPosMass Q ≤ Q.real {x}`. -/
theorem minPosMass_le_of_pos (Q : Measure X) {x : X} (hx : 0 < Q.real {x}) :
    minPosMass Q ≤ Q.real {x} := by
  have hmem : x ∈ posSupportFinset Q := (mem_posSupportFinset_iff Q x).2 hx
  rw [minPosMass_def, dite_eq_left ⟨x, hmem⟩]; exact Finset.inf'_le _ hmem

variable [MeasurableSingletonClass X]

private lemma sum_measureReal_singleton_eq_one (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  have huniv : (Set.univ : Set X) = ↑(Finset.univ : Finset X) := by ext x; simp
  rw [← probReal_univ (μ := μ), huniv, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

/-- Every probability measure $Q$ on a finite measurable singleton space $X$ has nonempty positive
support. -/
theorem posSupportFinset_nonempty (Q : Measure X) [IsProbabilityMeasure Q] :
    (posSupportFinset Q).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ x : X, Q.real {x} = 0 := fun x ↦ by
    have hx : x ∉ posSupportFinset Q := by simp [hne]
    rw [mem_posSupportFinset_iff] at hx; exact le_antisymm (not_lt.1 hx) measureReal_nonneg
  have hsum := sum_measureReal_singleton_eq_one Q; simp [hzero] at hsum

/-- For any probability measure $Q$ on a finite measurable singleton space $X$, the minimum
positive mass $p_{\min}(Q)$ is strictly positive. -/
theorem minPosMass_pos (Q : Measure X) [IsProbabilityMeasure Q] : 0 < minPosMass Q := by
  rw [minPosMass_def, dite_eq_left (posSupportFinset_nonempty Q), Finset.lt_inf'_iff]
  exact fun x hx ↦ (mem_posSupportFinset_iff Q x).1 hx

/-- On a finite measurable singleton space $X$, Mathlib's total-variation distance
`MeasureTheory.tvDist` coincides with the discrete $\ell_1$ sum
$\sum_{x \in X} |P(\{x\}) - Q(\{x\})|$. -/
theorem tvDist_eq_sum_abs_real (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tvDist P Q = ∑ x : X, |P.real {x} - Q.real {x}| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]

/-- On a finite measurable singleton space $X$, when $P \ll Q$, the canonical Pearson
$\chi^2$-divergence `InformationTheory.chiSqDiv` equals the discrete sum
$\sum_{x \in X} (P(\{x\}) - Q(\{x\}))^2 / Q(\{x\})$ (embedded in $\mathbb{R}_{\ge 0}^\infty$). -/
theorem chiSqDiv_eq_ofReal_sum_of_ac (P Q : Measure X) [IsFiniteMeasure Q] (hac : P ≪ Q) :
    chiSqDiv P Q = ENNReal.ofReal (∑ x : X, (P.real {x} - Q.real {x}) ^ 2 / Q.real {x}) := by
  rw [chiSqDiv_of_ac hac, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hQx : Q {x} = 0
  · simp [Measure.real, hQx]
  · have hQx_ne_top : Q {x} ≠ ∞ := measure_ne_top Q {x}
    have hQx_real_ne : Q.real {x} ≠ 0 :=
      mt ((ENNReal.toReal_eq_zero_iff (Q {x})).1) (by simp [hQx, hQx_ne_top])
    have hrn : (P.rnDeriv Q x).toReal = P.real {x} / Q.real {x} := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hQx hQx_ne_top, ENNReal.toReal_div]; rfl
    rw [hrn, ← ENNReal.ofReal_toReal hQx_ne_top, ← Measure.real,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; field_simp

/-- Real-valued discrete formula for `InformationTheory.chiSqDiv` on a finite measurable singleton
space $X$ under $P \ll Q$:
$(\chi^2(P \Vert Q))_{\mathbb{R}} = \sum_{x \in X} (P(\{x\}) - Q(\{x\}))^2 / Q(\{x\})$. -/
theorem toReal_chiSqDiv_eq_sum_of_ac (P Q : Measure X) [IsFiniteMeasure Q] (hac : P ≪ Q) :
    (chiSqDiv P Q).toReal = ∑ x : X, (P.real {x} - Q.real {x}) ^ 2 / Q.real {x} := by
  rw [chiSqDiv_eq_ofReal_sum_of_ac P Q hac,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)]

/-- On a finite measurable singleton space $X$, when $P \ll Q$, `(klDiv P Q).toReal` coincides with
`discreteKLDiv (fun x ↦ P.real {x}) (fun x ↦ Q.real {x})`. -/
theorem toReal_klDiv_eq_discreteKLDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    (klDiv P Q).toReal = discreteKLDiv (fun x ↦ P.real {x}) (fun x ↦ Q.real {x}) := by
  have hac_pt := (absolutelyContinuous_iff_forall_real_singleton P Q).1 hac
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr P Q) (μ := P) Integrable.of_finite, discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hPx : P.real {x} = 0
  · simp [hPx]
  · have hQx_meas : Q {x} ≠ 0 := fun h0 ↦ mt (hac_pt x) hPx (by simp [Measure.real, h0])
    rw [Measure.llr_eq_log_real_div_real_singleton P Q x hQx_meas (measure_ne_top _ _)]

end FiniteDivergence

section FiniteChiSqTop
variable [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a finite measurable singleton space $X$, `InformationTheory.chiSqDiv P Q` is finite whenever
$P \ll Q$. -/
theorem chiSqDiv_ne_top_of_ac (P Q : Measure X) [IsFiniteMeasure Q] (hac : P ≪ Q) :
    chiSqDiv P Q ≠ ∞ := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [chiSqDiv_eq_ofReal_sum_of_ac P Q hac]; exact ENNReal.ofReal_ne_top

/-- Measure-theoretic KL divergence is bounded above by canonical Pearson $\chi^2$-divergence in
$\mathbb{R}$ whenever $P \ll Q$ on a finite measurable singleton space $X$. -/
theorem toReal_klDiv_le_toReal_chiSqDiv (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hac : P ≪ Q) : (klDiv P Q).toReal ≤ (chiSqDiv P Q).toReal :=
  ENNReal.toReal_mono (chiSqDiv_ne_top_of_ac P Q hac) (klDiv_le_chiSqDiv P Q)

end FiniteChiSqTop

section FiniteDivergenceBounds
variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Discrete relative entropy is bounded above by the canonical Pearson $\chi^2$-divergence: for
probability measures $P$ and $Q$ on a finite measurable singleton space $X$ with $P \ll Q$,
$D(P \Vert Q) \le (\chi^2(P \Vert Q))_{\mathbb{R}}$. -/
theorem discreteKLDiv_le_toReal_chiSqDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    discreteKLDiv (fun x ↦ P.real {x}) (fun x ↦ Q.real {x}) ≤ (chiSqDiv P Q).toReal := by
  rw [← toReal_klDiv_eq_discreteKLDiv P Q hac]; exact toReal_klDiv_le_toReal_chiSqDiv P Q hac

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    nlinarith [ih hft, mul_nonneg (hf a (Finset.mem_insert_self a t)) (Finset.sum_nonneg hft)]

/-- Real-valued Pearson $\chi^2$-to-total-variation bound: on a finite measurable singleton space
$X$, whenever $P \ll Q$,
$(\chi^2(P \Vert Q))_{\mathbb{R}} \le \mathrm{tvDist}(P, Q)^2 / p_{\min}(Q)$. -/
theorem toReal_chiSqDiv_le_sq_tvDist_div_minPosMass (P Q : Measure X) [IsFiniteMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    (chiSqDiv P Q).toReal ≤ tvDist P Q ^ 2 / minPosMass Q := by
  have hac_pt := (absolutelyContinuous_iff_forall_real_singleton P Q).1 hac
  have hmin_pos : 0 < minPosMass Q := minPosMass_pos Q
  calc (chiSqDiv P Q).toReal
      = ∑ x : X, (P.real {x} - Q.real {x}) ^ 2 / Q.real {x} := toReal_chiSqDiv_eq_sum_of_ac P Q hac
    _ ≤ ∑ x : X, |P.real {x} - Q.real {x}| ^ 2 / minPosMass Q := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hQx : Q.real {x} = 0
        · simp [hac_pt x hQx, hQx]
        · rw [sq_abs]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos
            (minPosMass_le_of_pos Q (lt_of_le_of_ne measureReal_nonneg (Ne.symm hQx)))
    _ = (∑ x : X, |P.real {x} - Q.real {x}| ^ 2) / minPosMass Q := (Finset.sum_div _ _ _).symm
    _ ≤ tvDist P Q ^ 2 / minPosMass Q := by
        rw [tvDist_eq_sum_abs_real]
        exact div_le_div_of_nonneg_right
          (sum_sq_le_sq_sum_of_nonneg Finset.univ _ fun _ _ ↦ abs_nonneg _) hmin_pos.le

/-- Extended-nonnegative Pearson $\chi^2$-to-total-variation bound: on a finite measurable
singleton space $X$, whenever $P \ll Q$,
$\chi^2(P \Vert Q) \le \mathrm{ofReal}(\mathrm{tvDist}(P, Q)^2 / p_{\min}(Q))$. -/
theorem chiSqDiv_le_ofReal_sq_tvDist_div_minPosMass (P Q : Measure X) [IsFiniteMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    chiSqDiv P Q ≤ ENNReal.ofReal (tvDist P Q ^ 2 / minPosMass Q) := by
  rw [← ENNReal.ofReal_toReal (chiSqDiv_ne_top_of_ac P Q hac)]
  exact ENNReal.ofReal_le_ofReal (toReal_chiSqDiv_le_sq_tvDist_div_minPosMass P Q hac)

/-- Combined discrete KL-to-total-variation bound: for probability measures $P, Q$ on a finite
measurable singleton space $X$ with $P \ll Q$,
$D(P \Vert Q) \le \mathrm{tvDist}(P, Q)^2 / p_{\min}(Q)$. -/
theorem discreteKLDiv_le_sq_tvDist_div_minPosMass (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    discreteKLDiv (fun x ↦ P.real {x}) (fun x ↦ Q.real {x}) ≤
      tvDist P Q ^ 2 / minPosMass Q :=
  (discreteKLDiv_le_toReal_chiSqDiv P Q hac).trans
    (toReal_chiSqDiv_le_sq_tvDist_div_minPosMass P Q hac)

/-- Measure-theoretic combined KL-to-total-variation bound:
$(D(P \Vert Q))_{\mathbb{R}} \le \mathrm{tvDist}(P, Q)^2 / p_{\min}(Q)$. -/
theorem toReal_klDiv_le_sq_tvDist_div_minPosMass (P Q : Measure X) [IsFiniteMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) :
    (klDiv P Q).toReal ≤ tvDist P Q ^ 2 / minPosMass Q :=
  (toReal_klDiv_le_toReal_chiSqDiv P Q hac).trans
    (toReal_chiSqDiv_le_sq_tvDist_div_minPosMass P Q hac)

end FiniteDivergenceBounds

section GeneralPosterior
variable [MeasurableSpace W] [StandardBorelSpace W]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]

/-- General standard Borel posterior-variation mutual-information bound: for any standard Borel
learner space $W$ and finite-alphabet $X$, if the regular conditional distribution
`condDistrib X_rv W_rv P w` satisfies $\mathrm{tvDist}(P_{X \mid W = w}, P_X) \le \delta$ for
$(P_\# W)$-almost every $w$, then $I(W; X) \le \delta^2 / p_{\min}(P_X)$. -/
theorem toReal_mutualInfoRV_le_div_minPosMass_of_condDistrib_l1
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Measure X} [IsProbabilityMeasure P_X] {δ : ℝ}
    (hW : AEMeasurable W_rv P) (hX : AEMeasurable X_rv P) (hX_map : P.map X_rv = P_X)
    (hl1 : ∀ᵐ w ∂(P.map W_rv), tvDist (condDistrib X_rv W_rv P w) P_X ≤ δ) :
    (mutualInfoRV W_rv X_rv P).toReal ≤ δ ^ 2 / minPosMass P_X := by
  have hW_prob : IsProbabilityMeasure (P.map W_rv) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmi_eq : mutualInfoRV W_rv X_rv P =
      ∫⁻ w, klDiv (condDistrib X_rv W_rv P w) P_X ∂(P.map W_rv) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hW hX,
      Measure.snd_map_prodMk₀ hW hX, hX_map, ← Measure.compProd_const,
      ← ProbabilityTheory.compProd_map_condDistrib hW hX]
    exact TauCeti.klDiv_compProd_right
  have hae_lt : ∀ᵐ w ∂(P.map W_rv), klDiv (condDistrib X_rv W_rv P w) P_X < ∞ :=
    ae_lt_top (ProbabilityTheory.Kernel.measurable_klDiv
      (κ := condDistrib X_rv W_rv P) (η := Kernel.const W P_X))
      (hmi_eq ▸ mutualInfoRV_ne_top_of_finite_right hW hX)
  have hae_le : ∀ᵐ w ∂(P.map W_rv),
      klDiv (condDistrib X_rv W_rv P w) P_X ≤ ENNReal.ofReal (δ ^ 2 / minPosMass P_X) := by
    filter_upwards [hae_lt, hl1] with w hw_lt hw_l1
    exact (klDiv_le_chiSqDiv _ _).trans
      ((chiSqDiv_le_ofReal_sq_tvDist_div_minPosMass _ P_X (klDiv_ne_top_iff.1 hw_lt.ne).1).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ tvDist_nonneg hw_l1 2) (minPosMass_pos P_X).le)))
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (sq_nonneg δ) (minPosMass_pos P_X).le)
    (by rw [hmi_eq]; exact (lintegral_mono_ae hae_le).trans_eq (by simp))

private lemma avg_sqrt_min_det_le {n : ℕ} (hn : 0 < n) (σSq : ℝ≥0) {H c δ_n p : ℝ}
    (hc : c = 0) (hδ : 0 ≤ δ_n) :
    (n : ℝ)⁻¹ * ∑ _i : Fin n, Real.sqrt (2 * (σSq : ℝ) * min H (c + δ_n ^ 2 / p)) ≤
      δ_n * Real.sqrt (2 * (σSq : ℝ) / p) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_ne, hc, zero_add]
  refine (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans_eq ?_
  conv_rhs => rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg δ_n)]
  congr 1; ring

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Posterior-variation generalization bound (Corollary 1): for any standard Borel learner space
$W$, if each record $(X_i, Y_i)$ has marginal law $P_{XY}$ and
$\mathrm{tvDist}(P_{X_i \mid W = w}, P_X) \le \delta_i$ holds $(P_\# W)$-almost surely for every
$i$, then
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \frac{1}{n} \sum_{i=1}^n \sqrt{2\sigma^2 \min\{H(Y),
H(Y \mid X) + \delta_i^2 / p_{\min}(P_X)\}}$. -/
theorem cor_tv_gen_le
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} [IsProbabilityMeasure P_XY]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {δ : Fin n → ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (htv : ∀ i : Fin n, ∀ᵐ w ∂(P.map W_rv),
      tvDist (condDistrib (X_seq i) W_rv P w) P_XY.fst ≤ δ i)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y)) (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + (δ i) ^ 2 / minPosMass P_XY.fst)) := by
  have hX_id : ∀ i : Fin n, P.map (X_seq i) = P_XY.fst := fun i ↦ by
    rw [← hXY_id i, Measure.fst,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hX i).prodMk (hY i))]; rfl
  exact thm_individual_gen_le hn hW hX hY hXY_id
    (fun i ↦ toReal_mutualInfoRV_le_div_minPosMass_of_condDistrib_l1 hW (hX i) (hX_id i) (htv i))
    hℓ hsubG

/-- Deterministic uniform posterior-variation rate for general standard Borel learners: when
$H(Y \mid X) = 0$ and $\mathrm{tvDist}(P_{X_i \mid W = w}, P_X) \le \delta_n$ ($\delta_n \ge 0$)
holds $(P_\# W)$-almost surely for every coordinate $i$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \delta_n \sqrt{2\sigma^2 / p_{\min}(P_X)}$. -/
theorem cor_tv_gen_le_deterministic_uniform
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} [IsProbabilityMeasure P_XY]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {δ_n : ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0) (hδ : 0 ≤ δ_n)
    (htv : ∀ i : Fin n, ∀ᵐ w ∂(P.map W_rv),
      tvDist (condDistrib (X_seq i) W_rv P w) P_XY.fst ≤ δ_n)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y)) (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      δ_n * Real.sqrt (2 * (σSq : ℝ) / minPosMass P_XY.fst) :=
  (cor_tv_gen_le hn hW hX hY hXY_id (δ := fun _ ↦ δ_n) htv hℓ hsubG).trans
    (avg_sqrt_min_det_le hn σSq hdet hδ)

end GeneralPosterior

section DiscretePosterior
variable [MeasurableSpace X]

/-- Posterior conditional distribution $P_{X \mid W = w} = (P[\cdot \mid W = w])_\# X$ of $X$ given
$W = w$ for an elementary discrete event $\{W = w\}$. -/
def posteriorMeasure (W_rv : Ω → W) (X_rv : Ω → X) (P : Measure Ω) (w : W) : Measure X :=
  (P[|W_rv ⁻¹' {w}]).map X_rv

/-- Definitional unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def (W_rv : Ω → W) (X_rv : Ω → X) (P : Measure Ω) (w : W) :
    posteriorMeasure W_rv X_rv P w = (P[|W_rv ⁻¹' {w}]).map X_rv := by unfold posteriorMeasure; rfl

/-- When $P(W = w) > 0$, the posterior conditional distribution $P_{X \mid W = w}$ is a probability
measure on $X$. -/
theorem posteriorMeasure_isProbabilityMeasure {W_rv : Ω → W} (X_rv : Ω → X) {P : Measure Ω}
    [IsFiniteMeasure P] {w : W} (hw : 0 < P.real (W_rv ⁻¹' {w})) :
    IsProbabilityMeasure (posteriorMeasure W_rv X_rv P w) := by
  have _ : IsProbabilityMeasure (P[|W_rv ⁻¹' {w}]) :=
    cond_isProbabilityMeasure fun h0 ↦ hw.ne' (by simp [Measure.real, h0])
  rw [posteriorMeasure_def]; infer_instance

variable [MeasurableSingletonClass X]

/-- Pointwise singleton evaluation of `posteriorMeasure`:
$P_{X \mid W = w}(\{x\}) = P(W = w, X = x) / P(W = w)$. -/
theorem posteriorMeasure_real_singleton {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω}
    (hX : AEMeasurable X_rv P) (w : W) (x : X) :
    (posteriorMeasure W_rv X_rv P w).real {x} =
      P.real (W_rv ⁻¹' {w} ∩ X_rv ⁻¹' {x}) / P.real (W_rv ⁻¹' {w}) := by
  rw [posteriorMeasure_def, Measure.real,
    Measure.map_apply_of_aemeasurable (hX.mono_ac cond_absolutelyContinuous)
      (measurableSet_singleton x),
    ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ ((hX.nullMeasurable (measurableSet_singleton x)).mono
      Measure.restrict_le_self), Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real, div_eq_inv_mul]

private lemma posteriorMeasure_ac_marginal {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X_rv P) {P_X : Measure X} (hX_map : P.map X_rv = P_X)
    (w : W) (x : X) (hx : P_X.real {x} = 0) : (posteriorMeasure W_rv X_rv P w).real {x} = 0 := by
  rw [posteriorMeasure_real_singleton hX]
  have hX_zero : P.real (X_rv ⁻¹' {x}) = 0 := by
    rwa [← hX_map, Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x)]
      at hx
  rw [le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hX_zero) measureReal_nonneg,
    zero_div]

variable [Fintype X]

/-- Decomposition of mutual information as the expected KL divergence from the discrete posterior
$P_{X \mid W = w}$ to the prior marginal $P_X$:
$I(W; X) = \sum_{w \in W} P(W = w)\, D(P_{X \mid W = w} \Vert P_X)$. -/
theorem toReal_mutualInfoRV_eq_sum_posterior_discreteKLDiv
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hX : AEMeasurable X_rv P) :
    (mutualInfoRV W_rv X_rv P).toReal =
      ∑ w : W, P.real (W_rv ⁻¹' {w}) *
        discreteKLDiv (fun x ↦ (posteriorMeasure W_rv X_rv P w).real {x})
          (fun x ↦ (P.map X_rv).real {x}) := by
  let ρ : Measure (W × X) := P.map fun ω ↦ (W_rv ω, X_rv ω)
  have hac := (klDiv_ne_top_iff.1 (mutualInfo_def ρ ▸ mutualInfo_ne_top_of_fintype ρ)).1
  rw [mutualInfoRV_def, mutualInfo_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr ρ (ρ.fst.prod ρ.snd)) (μ := ρ) Integrable.of_finite,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul]
  have hρ_wx : ρ.real {(w, x)} = P.real (W_rv ⁻¹' {w} ∩ X_rv ⁻¹' {x}) := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hW.prodMk hX)
      (measurableSet_singleton (w, x)), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]; rfl
  have hρ_w : ρ.fst.real {w} = P.real (W_rv ⁻¹' {w}) := by
    rw [Measure.fst_map_prodMk₀ hW hX, Measure.real,
      Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w)]; rfl
  rw [posteriorMeasure_real_singleton hX w x, hρ_wx]
  by_cases hwx : P.real (W_rv ⁻¹' {w} ∩ X_rv ⁻¹' {x}) = 0
  · simp [hwx]
  · have hwx_pos : 0 < P.real (W_rv ⁻¹' {w} ∩ X_rv ⁻¹' {x}) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hwx)
    have hw_pos : 0 < P.real (W_rv ⁻¹' {w}) :=
      lt_of_lt_of_le hwx_pos (measureReal_mono Set.inter_subset_left)
    have hx_pos : 0 < (P.map X_rv).real {x} := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x)]
      exact lt_of_lt_of_le hwx_pos (measureReal_mono Set.inter_subset_right)
    have hprod_real : (ρ.fst.prod ρ.snd).real {(w, x)} =
        P.real (W_rv ⁻¹' {w}) * (P.map X_rv).real {x} := by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real, ← Measure.real, hρ_w, Measure.snd_map_prodMk₀ hW hX]
    have hprod_ne : (ρ.fst.prod ρ.snd) {(w, x)} ≠ 0 := fun h0 ↦ by
      have hp0 : (ρ.fst.prod ρ.snd).real {(w, x)} = 0 := by simp [Measure.real, h0]
      linarith [hprod_real, mul_pos hw_pos hx_pos]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (w, x) hprod_ne (measure_ne_top _ _),
      hρ_wx, hprod_real, div_div]; have := hw_pos.ne'; field_simp

/-- Pointwise discrete posterior-variation KL bound: for any $w \in W$ with $P(W = w) > 0$
satisfying $\mathrm{tvDist}(P_{X \mid W = w}, P_X) \le \delta$,
$D(P_{X \mid W = w} \Vert P_X) \le \delta^2 / p_{\min}(P_X)$. -/
theorem posterior_discreteKLDiv_le_div_minPosMass
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Measure X} [IsProbabilityMeasure P_X] {δ : ℝ} (hX : AEMeasurable X_rv P)
    (hX_map : P.map X_rv = P_X) {w : W} (hw : 0 < P.real (W_rv ⁻¹' {w}))
    (hl1 : tvDist (posteriorMeasure W_rv X_rv P w) P_X ≤ δ) :
    discreteKLDiv (fun x ↦ (posteriorMeasure W_rv X_rv P w).real {x}) (fun x ↦ P_X.real {x}) ≤
      δ ^ 2 / minPosMass P_X := by
  have _ : IsProbabilityMeasure (posteriorMeasure W_rv X_rv P w) :=
    posteriorMeasure_isProbabilityMeasure X_rv hw
  have hac : posteriorMeasure W_rv X_rv P w ≪ P_X :=
    (absolutelyContinuous_iff_forall_real_singleton _ _).2
      (posteriorMeasure_ac_marginal (W_rv := W_rv) hX hX_map w)
  exact (discreteKLDiv_le_sq_tvDist_div_minPosMass (posteriorMeasure W_rv X_rv P w) P_X hac).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ tvDist_nonneg hl1 2) (minPosMass_pos P_X).le)

variable [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Averaged discrete posterior-variation mutual-information bound: for finite $W$, if
$\mathrm{tvDist}(P_{X \mid W = w}, P_X) \le \delta$ for every $w \in W$ with $P(W = w) > 0$, then
$I(W; X) \le \delta^2 / p_{\min}(P_X)$. -/
theorem toReal_mutualInfoRV_le_div_minPosMass_of_posterior_l1
    {W_rv : Ω → W} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Measure X} [IsProbabilityMeasure P_X] {δ : ℝ} (hW : AEMeasurable W_rv P)
    (hX : AEMeasurable X_rv P) (hX_map : P.map X_rv = P_X)
    (hl1 : ∀ w : W, 0 < P.real (W_rv ⁻¹' {w}) →
      tvDist (posteriorMeasure W_rv X_rv P w) P_X ≤ δ) :
    (mutualInfoRV W_rv X_rv P).toReal ≤ δ ^ 2 / minPosMass P_X := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [toReal_mutualInfoRV_eq_sum_posterior_discreteKLDiv hW hX, hX_map]
  have hsum_w : ∑ w : W, P.real (W_rv ⁻¹' {w}) = 1 := by
    rw [← sum_measureReal_singleton_eq_one (P.map W_rv)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    symm; rw [Measure.real, Measure.map_apply_of_aemeasurable hW (measurableSet_singleton w)]; rfl
  refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum_w, one_mul])
  by_cases hw : P.real (W_rv ⁻¹' {w}) = 0
  · simp [hw]
  · have hw_pos : 0 < P.real (W_rv ⁻¹' {w}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hw)
    exact mul_le_mul_of_nonneg_left
      (posterior_discreteKLDiv_le_div_minPosMass hX hX_map hw_pos (hl1 w hw_pos)) hw_pos.le

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Elementary discrete posterior-variation generalization bound (finite-$W$ Corollary 1): if each
record $(X_i, Y_i)$ has marginal law $P_{XY}$ and
$\mathrm{tvDist}(P_{X_i \mid W = w}, P_X) \le \delta_i$ for every $i$ and every supported output
$w$, then
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \frac{1}{n} \sum_{i=1}^n \sqrt{2\sigma^2 \min\{H(Y),
H(Y \mid X) + \delta_i^2 / p_{\min}(P_X)\}}$. -/
theorem cor_tv_gen_le_discrete
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} [IsProbabilityMeasure P_XY]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {δ : Fin n → ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (htv : ∀ (i : Fin n) (w : W), 0 < P.real (W_rv ⁻¹' {w}) →
      tvDist (posteriorMeasure W_rv (X_seq i) P w) P_XY.fst ≤ δ i)
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + (δ i) ^ 2 / minPosMass P_XY.fst)) := by
  have : DiscreteMeasurableSpace W := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  have hX_id : ∀ i : Fin n, P.map (X_seq i) = P_XY.fst := fun i ↦ by
    rw [← hXY_id i, Measure.fst,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hX i).prodMk (hY i))]; rfl
  exact thm_individual_gen_le hn hW hX hY hXY_id
    (fun i ↦ toReal_mutualInfoRV_le_div_minPosMass_of_posterior_l1 hW (hX i) (hX_id i) (htv i))
    (fun _ ↦ Measurable.of_discrete) hsubG

/-- Elementary discrete deterministic uniform posterior-variation rate (finite-$W$): when
$H(Y \mid X) = 0$ and $\mathrm{tvDist}(P_{X_i \mid W = w}, P_X) \le \delta_n$ ($\delta_n \ge 0$)
for every coordinate $i$ and every supported output $w$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \delta_n \sqrt{2\sigma^2 / p_{\min}(P_X)}$. -/
theorem cor_tv_gen_le_deterministic_uniform_discrete
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} [IsProbabilityMeasure P_XY]
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {δ_n : ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY_id : ∀ i : Fin n, P.map (fun ω ↦ (X_seq i ω, Y_seq i ω)) = P_XY)
    (hdet : condEntropyReal (P_XY.map Prod.swap) = 0) (hδ : 0 ≤ δ_n)
    (htv : ∀ (i : Fin n) (w : W), 0 < P.real (W_rv ⁻¹' {w}) →
      tvDist (posteriorMeasure W_rv (X_seq i) P w) P_XY.fst ≤ δ_n)
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      δ_n * Real.sqrt (2 * (σSq : ℝ) / minPosMass P_XY.fst) :=
  (cor_tv_gen_le_discrete hn hW hX hY hXY_id (δ := fun _ ↦ δ_n) htv hsubG).trans
    (avg_sqrt_min_det_le hn σSq hdet hδ)

end DiscretePosterior
end PosteriorVariation
end Papers.arxiv_2610_15847
end

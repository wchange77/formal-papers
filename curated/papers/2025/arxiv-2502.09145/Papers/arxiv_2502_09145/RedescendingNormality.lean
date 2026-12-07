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
public import Papers.arxiv_2502_09145.RedescendingConsistency

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Asymptotic Normality of Redescending M-Estimators

Asymptotic distribution of redescending (`ψStar = 0`) location M-estimators under a fixed
asymptotic proportion of contaminated observations (`arXiv:2502.09145`).

## Main declarations

- `mEstimator_asymptotically_normal`: Asymptotic Distribution Theorem, proving that all sample
  M-estimator minimizers lie within
  `o_p(n⁻¹/²)` of the oracle minimizer `μHatZeta` on high-probability measurable sets, and that a
  measurable minimizer sequence `μHat` exists with `√|ζ n| * (μHat n - μ₀)` asymptotically
  `N(0, σ₀^2 * Vς)`.

## Source correspondence

- `\label{theorem-distribution}` in Section 3.3 and Appendix A of
  `main.tex` (`arXiv:2502.09145`).

## Formalization Notes

- In the proof of `\label{theorem-distribution}` (`main.tex` line 673), the text claims
  `|μHat| < C n⁻¹/²` from `\label{theorem-consistency}`, which only yields `|μHat| = o_p(1)`;
  the `o_p(1)` bound already suffices for `h⁻¹ ∑ |ρ''(v_i^*) - ρ''(u_i)| → 0` and
  `h⁻¹ ∑ |ρ''(v_i^*) - ρ''(u_i)| |u_i| → 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09145

section NormalityHelpers

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

private lemma compl_lt_of_one_sub_lt' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) {γ : ℝ}
    (hprob : 1 - γ < μ.real S) : μ.real Sᶜ < γ := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
  rw [measureReal_def] at hprob ⊢; linarith

private lemma one_sub_lt_of_compl_lt' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) {γ : ℝ}
    (hcompl : μ.real Sᶜ < γ) : 1 - γ < μ.real S := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
  rw [measureReal_def] at hcompl ⊢; linarith

private lemma tendsto_measureReal_zero' {E : (n : ℕ) → Set (Ω n)}
    (h : Tendsto (fun n ↦ P n (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 0) := by
  simpa [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private lemma good_sum_affine_eq' {n : ℕ} (ζ : Finset (Fin n)) (ρ : ℝ → ℝ) (e : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) (ς m : ℝ) :
    ∑ i ∈ ζ, ρ ((μ₀ + σ₀ * e i - m) / (σ₀ * ς)) = ∑ i ∈ ζ, ρ ((e i - (m - μ₀) / σ₀) / ς) :=
  Finset.sum_congr rfl fun i _ ↦ congrArg ρ (by field_simp [hσ₀]; ring)

private lemma mvt_diff_inequality {ρ : ℝ → ℝ} (hdiff : ContDiff ℝ 2 ρ)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv (deriv ρ)))
    {n : ℕ} (ζ : Finset (Fin n)) (e : Fin n → ℝ)
    {ς σHat μ μZ : ℝ} (hς : 0 < ς) (hσ : 0 < σHat)
    (hfoc_μ : ∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) = 0)
    (hfoc_μZ : ∑ i ∈ ζ, deriv ρ ((e i - μZ) / ς) = 0) :
    let u : Fin n → ℝ := fun i ↦ e i / ς
    let A : ℝ := (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) + (ζ.card : ℝ) * (|μ| / σHat))
    let B : ℝ := (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, (u i) ^ 2) +
      (|μ| / σHat) * (∑ i ∈ ζ, |u i|))
    let C : ℝ := (L : ℝ) * ((ζ.card : ℝ) * (|μZ| / ς))
    |μ - μZ| * ((∑ i ∈ ζ, deriv (deriv ρ) (u i)) - A) ≤
      |ς - σHat| * (|∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i| +
        (|μZ| / ς) * |∑ i ∈ ζ, deriv (deriv ρ) (u i)| + B + (|μZ| / ς) * A) +
      |μZ| * (σHat / ς) * (A + C) := by
  dsimp only
  set u : Fin n → ℝ := fun i ↦ e i / ς
  set v : Fin n → ℝ := fun i ↦ (e i - μ) / σHat
  set w : Fin n → ℝ := fun i ↦ (e i - μZ) / ς
  have hρ'_diff := hdiff.differentiable_deriv_two
  choose vs hvs_dist hvs_eq using fun i ↦ exists_mvt_between hρ'_diff (u i) (v i)
  choose ws hws_dist hws_eq using fun i ↦ exists_mvt_between hρ'_diff (u i) (w i)
  have hsum_v : ∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (v i - u i) = -(∑ i ∈ ζ, deriv ρ (u i)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hvs_eq i).symm, Finset.sum_sub_distrib, hfoc_μ, zero_sub]
  have hsum_w : ∑ i ∈ ζ, deriv (deriv ρ) (ws i) * (w i - u i) = -(∑ i ∈ ζ, deriv ρ (u i)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hws_eq i).symm, Finset.sum_sub_distrib, hfoc_μZ, zero_sub]
  have hdiff_eq : ∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (v i - w i) +
      ∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i)) * (w i - u i) = 0 := by
    have hsplit : ∑ i ∈ ζ, (deriv (deriv ρ) (vs i) * (v i - u i) -
        deriv (deriv ρ) (ws i) * (w i - u i)) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hsplit
  have hvw (i : Fin n) : v i - w i = ((u i - μZ / ς) * (ς - σHat) - (μ - μZ)) / σHat := by
    dsimp only [u, v, w]; field_simp [hς.ne', hσ.ne']; ring
  have hwu (i : Fin n) : w i - u i = -μZ / ς := by dsimp only [u, w]; ring
  have halg : (μ - μZ) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i)) =
      (ς - σHat) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (u i - μZ / ς)) -
      μZ * (σHat / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))) := by
    have h1 : ∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (v i - w i) =
        ((ς - σHat) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (u i - μZ / ς)) -
          (μ - μZ) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i))) / σHat := by
      simp_rw [hvw, ← mul_div_assoc, ← Finset.sum_div]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i)) * (w i - u i) =
        -(μZ / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))) := by
      simp_rw [hwu, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2] at hdiff_eq
    have h3 := congrArg (· * σHat) hdiff_eq
    simp only [zero_mul, add_mul, div_mul_cancel₀ _ hσ.ne'] at h3
    linarith [show -(μZ / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))) *
      σHat = -(μZ * (σHat / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))))
      by ring]
  have hdv_pt (i : Fin n) : |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| ≤
      (L : ℝ) * (|u i| * |ς - σHat| / σHat + |μ| / σHat) := by
    have h1 : |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| ≤ (L : ℝ) * |vs i - u i| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul (vs i) (u i)
    have hvu : v i - u i = (u i * (ς - σHat) - μ) / σHat := by
      dsimp only [u, v]; field_simp [hς.ne', hσ.ne']; ring
    have h2 : |v i - u i| ≤ |u i| * |ς - σHat| / σHat + |μ| / σHat := by
      rw [hvu, abs_div, abs_of_pos hσ, ← add_div]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq (by rw [abs_mul])) hσ.le
    exact h1.trans (mul_le_mul_of_nonneg_left ((hvs_dist i).trans h2) L.coe_nonneg)
  have hdw_pt (i : Fin n) : |deriv (deriv ρ) (ws i) - deriv (deriv ρ) (u i)| ≤
      (L : ℝ) * (|μZ| / ς) := by
    have h1 : |deriv (deriv ρ) (ws i) - deriv (deriv ρ) (u i)| ≤ (L : ℝ) * |ws i - u i| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul (ws i) (u i)
    have h2 : |w i - u i| = |μZ| / ς := by rw [hwu, abs_div, abs_neg, abs_of_pos hς]
    exact h1.trans (mul_le_mul_of_nonneg_left ((hws_dist i).trans_eq h2) L.coe_nonneg)
  have hsum_dv : ∑ i ∈ ζ, |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| ≤
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) + (ζ.card : ℝ) * (|μ| / σHat)) := by
    refine (Finset.sum_le_sum fun i _ ↦ hdv_pt i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_dvu : ∑ i ∈ ζ, |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| * |u i| ≤
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, (u i) ^ 2) + (|μ| / σHat) * (∑ i ∈ ζ, |u i|)) := by
    have hpt (i : Fin n) : |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| * |u i| ≤
        (L : ℝ) * ((|ς - σHat| / σHat) * (u i) ^ 2 + (|μ| / σHat) * |u i|) :=
      (mul_le_mul_of_nonneg_right (hdv_pt i) (abs_nonneg (u i))).trans_eq
        (by rw [← sq_abs (u i)]; ring)
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_dw : ∑ i ∈ ζ, |deriv (deriv ρ) (ws i) - deriv (deriv ρ) (u i)| ≤
      (L : ℝ) * ((ζ.card : ℝ) * (|μZ| / ς)) :=
    (Finset.sum_le_sum fun i _ ↦ hdw_pt i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hlhs : |μ - μZ| * ((∑ i ∈ ζ, deriv (deriv ρ) (u i)) -
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) + (ζ.card : ℝ) * (|μ| / σHat))) ≤
      |(μ - μZ) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i))| := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have habs : |(∑ i ∈ ζ, deriv (deriv ρ) (vs i)) - (∑ i ∈ ζ, deriv (deriv ρ) (u i))| ≤
        ∑ i ∈ ζ, |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| := by
      rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    linarith [(abs_le.mp habs).1, le_abs_self (∑ i ∈ ζ, deriv (deriv ρ) (vs i))]
  have hrhs1 : |∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (u i - μZ / ς)| ≤
      |∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i| + (|μZ| / ς) * |∑ i ∈ ζ, deriv (deriv ρ) (u i)| +
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, (u i) ^ 2) + (|μ| / σHat) * (∑ i ∈ ζ, |u i|)) +
      (|μZ| / ς) * ((L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) +
        (ζ.card : ℝ) * (|μ| / σHat))) := by
    have hdecomp : ∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (u i - μZ / ς) =
        (∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i) - (μZ / ς) * (∑ i ∈ ζ, deriv (deriv ρ) (u i)) +
        (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)) * u i) -
        (μZ / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdecomp]
    have ht1 := abs_sub ((∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i) -
      (μZ / ς) * (∑ i ∈ ζ, deriv (deriv ρ) (u i)) +
      (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)) * u i))
      ((μZ / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i))))
    have ht2 := abs_add_le ((∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i) -
      (μZ / ς) * (∑ i ∈ ζ, deriv (deriv ρ) (u i)))
      (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)) * u i)
    have ht3 := abs_sub (∑ i ∈ ζ, deriv (deriv ρ) (u i) * u i)
      ((μZ / ς) * (∑ i ∈ ζ, deriv (deriv ρ) (u i)))
    have hb1 : |(μZ / ς) * (∑ i ∈ ζ, deriv (deriv ρ) (u i))| =
        (|μZ| / ς) * |∑ i ∈ ζ, deriv (deriv ρ) (u i)| := by rw [abs_mul, abs_div, abs_of_pos hς]
    have hb2 : |∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)) * u i| ≤
        ∑ i ∈ ζ, |deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| * |u i| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i ↦ (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)) * u i) ζ
    have hb3 : |(μZ / ς) * (∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)))| ≤
        (|μZ| / ς) * ((L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) +
          (ζ.card : ℝ) * (|μ| / σHat))) := by
      rw [abs_mul, abs_div, abs_of_pos hς]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_dv)
        (by positivity)
    linarith
  have hrhs2 : |∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))| ≤
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |u i|) + (ζ.card : ℝ) * (|μ| / σHat)) +
      (L : ℝ) * ((ζ.card : ℝ) * (|μZ| / ς)) := by
    have h1 : |∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))| ≤
        ∑ i ∈ ζ, (|deriv (deriv ρ) (vs i) - deriv (deriv ρ) (u i)| +
          |deriv (deriv ρ) (ws i) - deriv (deriv ρ) (u i)|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_sub_comm (deriv (deriv ρ) (ws i))]; exact abs_sub_le _ _ _)
    rw [Finset.sum_add_distrib] at h1; linarith
  have habs_alg : |(μ - μZ) * (∑ i ∈ ζ, deriv (deriv ρ) (vs i))| ≤
      |ς - σHat| * |∑ i ∈ ζ, deriv (deriv ρ) (vs i) * (u i - μZ / ς)| +
      |μZ| * (σHat / ς) * |∑ i ∈ ζ, (deriv (deriv ρ) (vs i) - deriv (deriv ρ) (ws i))| := by
    rw [halg]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hσ hς)]
  linarith [mul_le_mul_of_nonneg_left hrhs1 (abs_nonneg (ς - σHat)),
    mul_le_mul_of_nonneg_left hrhs2 (mul_nonneg (abs_nonneg μZ) (div_pos hσ hς).le)]

private lemma mvt_diff_inequality_avg {ρ : ℝ → ℝ} (hdiff : ContDiff ℝ 2 ρ)
    {L : ℝ≥0} (hL : LipschitzWith L (deriv (deriv ρ))) {Lr : ℝ} (hL_le : (L : ℝ) ≤ Lr)
    {n : ℕ} (ζ : Finset (Fin n)) (hζ_ne : ζ.Nonempty) (e : Fin n → ℝ)
    {ς σHat μ μZ : ℝ} (hς : 0 < ς) (hσ : 0 < σHat)
    (hfoc_μ : ∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) = 0)
    (hfoc_μZ : ∑ i ∈ ζ, deriv ρ ((e i - μZ) / ς) = 0) :
    let h : ℝ := (ζ.card : ℝ)
    let cur_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς)
    let cr_avg : ℝ := (√h)⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) * (e i / ς)
    let u2_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, (e i / ς) ^ 2
    let u1_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, |e i / ς|
    |μ - μZ| * (cur_avg - Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)) ≤
      |ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
        Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) +
        (|μZ| / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat))) +
      |μZ| * (σHat / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) +
        Lr * (|μZ| / ς)) := by
  dsimp only
  set h : ℝ := (ζ.card : ℝ)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  set cur_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς)
  set cr_avg : ℝ := (√h)⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) * (e i / ς)
  set u2_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, (e i / ς) ^ 2
  set u1_avg : ℝ := h⁻¹ * ∑ i ∈ ζ, |e i / ς|
  have hmain_raw := mvt_diff_inequality hdiff hL ζ e hς hσ hfoc_μ hfoc_μZ
  dsimp only at hmain_raw
  have hmain_avg := mul_le_mul_of_nonneg_left hmain_raw (inv_nonneg.mpr hh_pos.le)
  have hcr_rel : h⁻¹ * |∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) * (e i / ς)| = |cr_avg| / √h := by
    dsimp only [cr_avg]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h)), div_eq_inv_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hh_pos.le]
  have hcur_rel : h⁻¹ * |∑ i ∈ ζ, deriv (deriv ρ) (e i / ς)| = |cur_avg| := by
    dsimp only [cur_avg]; rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hL_eq_lhs : h⁻¹ * (|μ - μZ| * ((∑ i ∈ ζ, deriv (deriv ρ) (e i / ς)) -
      (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |e i / ς|) + h * (|μ| / σHat)))) =
      |μ - μZ| * (cur_avg - (L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)) := by
    dsimp only [cur_avg, u1_avg]; field_simp [hh_pos.ne']
  have hL_eq_rhs : h⁻¹ * (|ς - σHat| * (|∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) * (e i / ς)| +
        (|μZ| / ς) * |∑ i ∈ ζ, deriv (deriv ρ) (e i / ς)| +
        (L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, (e i / ς) ^ 2) +
          (|μ| / σHat) * (∑ i ∈ ζ, |e i / ς|)) +
        (|μZ| / ς) * ((L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |e i / ς|) + h * (|μ| / σHat)))) +
      |μZ| * (σHat / ς) * ((L : ℝ) * (|ς - σHat| / σHat * (∑ i ∈ ζ, |e i / ς|) +
        h * (|μ| / σHat)) + (L : ℝ) * (h * (|μZ| / ς)))) =
      |ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
        (L : ℝ) * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) +
        (|μZ| / ς) * ((L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat))) +
      |μZ| * (σHat / ς) * ((L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) +
        (L : ℝ) * (|μZ| / ς)) := by
    rw [← hcr_rel, ← hcur_rel]; dsimp only [u1_avg, u2_avg]; field_simp [hh_pos.ne']
  rw [hL_eq_lhs, hL_eq_rhs] at hmain_avg
  have hu1_nn : 0 ≤ u1_avg := mul_nonneg (inv_nonneg.mpr hh_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hu2_nn : 0 ≤ u2_avg := mul_nonneg (inv_nonneg.mpr hh_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmono1 : (L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) ≤
      Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) :=
    mul_le_mul_of_nonneg_right hL_le (by positivity)
  have hmono2 : (L : ℝ) * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) ≤
      Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) :=
    mul_le_mul_of_nonneg_right hL_le (by positivity)
  have hmono3 : (L : ℝ) * (|μZ| / ς) ≤ Lr * (|μZ| / ς) :=
    mul_le_mul_of_nonneg_right hL_le (by positivity)
  have hlhs_m : |μ - μZ| * (cur_avg - Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)) ≤
      |μ - μZ| * (cur_avg - (L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hrhs_m1 : |ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
      (L : ℝ) * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) +
      (|μZ| / ς) * ((L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat))) ≤
      |ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
      Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) +
      (|μZ| / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat))) :=
    mul_le_mul_of_nonneg_left (by nlinarith [div_nonneg (abs_nonneg μZ) hς.le]) (abs_nonneg _)
  have hrhs_m2 : |μZ| * (σHat / ς) * ((L : ℝ) * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) +
      (L : ℝ) * (|μZ| / ς)) ≤
      |μZ| * (σHat / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) + Lr * (|μZ| / ς)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private lemma algebraic_rate_bound {c₀ ς Lr δ K_σ K_cr K_μZ K_u2 K_u1 s h σHat μ μZ cur_avg cr_avg
    u2_avg u1_avg : ℝ} (hc₀ : 0 < c₀) (hς : 0 < ς) (hLr : 0 < Lr)
    (hK_σ : 0 < K_σ) (hK_μZ : 0 < K_μZ)
    (hs_pos : 0 < s) (hh_pos : 0 < h) (h_ratio : s / √h ≤ 2)
    (hσ_diff : |ς - σHat| ≤ K_σ / s) (hσ_lo : ς / 2 < σHat) (hσ_hi : σHat < 2 * ς)
    (hcur_lo : c₀ / 2 < cur_avg) (hcur_hi : |cur_avg| ≤ 3 * c₀ / 2)
    (hcr_hi : |cr_avg| ≤ K_cr) (hμZ_hi : √h * |μZ| ≤ K_μZ)
    (hu2_hi : u2_avg ≤ K_u2) (hu1_hi : u1_avg ≤ K_u1)
    (hu2_nn : 0 ≤ u2_avg) (hu1_nn : 0 ≤ u1_avg)
    (hη_1 : Lr * (2 * |μ| / ς) < c₀ / 8)
    (hη_2 : K_σ * (Lr * (2 * |μ| / ς) * K_u1) < δ * c₀ / 32)
    (hη_3 : 4 * K_μZ * (Lr * (2 * |μ| / ς)) < δ * c₀ / 32)
    (hs_1 : Lr * (2 * K_σ / (ς * s) * K_u1) < c₀ / 8)
    (hs_2 : K_σ * (K_cr / √h) < δ * c₀ / 32)
    (hs_3 : K_σ * ((2 * K_μZ / (ς * s)) * (3 * c₀ / 2)) < δ * c₀ / 32)
    (hs_4 : K_σ * (Lr * (2 * K_σ / (ς * s) * K_u2)) < δ * c₀ / 32)
    (hs_5 : K_σ * ((2 * K_μZ / (ς * s)) * (c₀ / 4)) < δ * c₀ / 32)
    (hs_6 : 4 * K_μZ * (Lr * (2 * K_σ / (ς * s) * K_u1)) < δ * c₀ / 32)
    (hs_7 : 4 * K_μZ * (Lr * (2 * K_μZ / (ς * s))) < δ * c₀ / 32)
    (hmain : |μ - μZ| * (cur_avg - Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)) ≤
      |ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
        Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) +
        (|μZ| / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat))) +
      |μZ| * (σHat / ς) * (Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat) +
        Lr * (|μZ| / ς))) :
    s * |μ - μZ| ≤ δ := by
  have hσ_pos : 0 < σHat := (half_pos hς).trans hσ_lo
  have hinv_σ : σHat⁻¹ ≤ 2 / ς := by rw [inv_eq_one_div, div_le_div_iff₀ hσ_pos hς]; linarith
  have hσ_rat : |ς - σHat| / σHat ≤ 2 * K_σ / (ς * s) := by
    rw [div_eq_mul_inv]
    calc |ς - σHat| * σHat⁻¹ ≤ (K_σ / s) * (2 / ς) :=
          mul_le_mul hσ_diff hinv_σ (inv_nonneg.mpr hσ_pos.le) (by positivity)
      _ = 2 * K_σ / (ς * s) := by ring
  have hμ_rat : |μ| / σHat ≤ 2 * |μ| / ς := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv_σ (abs_nonneg _)).trans_eq (by ring)
  have hμZ_s : |μZ| ≤ 2 * K_μZ / s := by
    have h1 : |μZ| ≤ K_μZ / √h := (le_div_iff₀' (Real.sqrt_pos.mpr hh_pos)).mpr hμZ_hi
    have h2 : s * |μZ| ≤ 2 * K_μZ := by
      calc s * |μZ| ≤ s * (K_μZ / √h) := mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ = (s / √h) * K_μZ := by ring
        _ ≤ 2 * K_μZ := mul_le_mul_of_nonneg_right h_ratio hK_μZ.le
    exact (le_div_iff₀' hs_pos).mpr h2
  have hμZ_div : |μZ| / ς ≤ 2 * K_μZ / (ς * s) :=
    (div_le_div_of_nonneg_right hμZ_s hς.le).trans_eq (by ring)
  set A := Lr * (|ς - σHat| / σHat * u1_avg + |μ| / σHat)
  have hA_le : A ≤ Lr * (2 * K_σ / (ς * s) * K_u1) + Lr * (2 * |μ| / ς) := by
    dsimp only [A]; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hσ_rat hu1_hi hu1_nn (by positivity))
      hμ_rat) hLr.le
  have hA_lt_c4 : A < c₀ / 4 := by linarith
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hlhs_ge : (c₀ / 4) * |μ - μZ| ≤ |μ - μZ| * (cur_avg - A) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hB_le : Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) ≤
      Lr * (2 * K_σ / (ς * s) * K_u2) + Lr * (2 * |μ| / ς) * K_u1 := by
    have h3 : Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) ≤
        Lr * (2 * K_σ / (ς * s) * K_u2 + (2 * |μ| / ς) * K_u1) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hσ_rat hu2_hi hu2_nn (by positivity))
        (mul_le_mul hμ_rat hu1_hi hu1_nn (by positivity))) hLr.le
    linarith
  have ht_cr : |cr_avg| / √h ≤ K_cr / √h := div_le_div_of_nonneg_right hcr_hi (Real.sqrt_nonneg h)
  have ht_cur : (|μZ| / ς) * |cur_avg| ≤ (2 * K_μZ / (ς * s)) * (3 * c₀ / 2) :=
    mul_le_mul hμZ_div hcur_hi (abs_nonneg _) (by positivity)
  have ht_μZA : (|μZ| / ς) * A ≤ (2 * K_μZ / (ς * s)) * (c₀ / 4) :=
    mul_le_mul hμZ_div hA_lt_c4.le hA_nn (by positivity)
  have h_term1 : s * (|ς - σHat| * (|cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
      Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) + (|μZ| / ς) * A)) ≤
      5 * (δ * c₀ / 32) := by
    have hbig : |cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
        Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) + (|μZ| / ς) * A ≤
        K_cr / √h + (2 * K_μZ / (ς * s)) * (3 * c₀ / 2) + Lr * (2 * K_σ / (ς * s) * K_u2) +
        Lr * (2 * |μ| / ς) * K_u1 + (2 * K_μZ / (ς * s)) * (c₀ / 4) := by linarith
    have hsσ : s * |ς - σHat| ≤ K_σ := (le_div_iff₀' hs_pos).mp hσ_diff
    have hnn : 0 ≤ |cr_avg| / √h + (|μZ| / ς) * |cur_avg| +
        Lr * (|ς - σHat| / σHat * u2_avg + (|μ| / σHat) * u1_avg) + (|μZ| / ς) * A := by
      positivity
    rw [← mul_assoc]
    calc (s * |ς - σHat|) * _ ≤ K_σ * _ := mul_le_mul hsσ hbig hnn hK_σ.le
      _ ≤ 5 * (δ * c₀ / 32) := by linarith
  have h_term2 : s * (|μZ| * (σHat / ς) * (A + Lr * (|μZ| / ς))) ≤ 3 * (δ * c₀ / 32) := by
    have hsμZ : s * (|μZ| * (σHat / ς)) ≤ 4 * K_μZ := by
      have h1 : s * |μZ| ≤ 2 * K_μZ := (le_div_iff₀' hs_pos).mp hμZ_s
      have h2 : σHat / ς ≤ 2 := (div_le_iff₀ hς).mpr (by linarith)
      rw [← mul_assoc]; exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    have hAC : A + Lr * (|μZ| / ς) ≤ Lr * (2 * K_σ / (ς * s) * K_u1) + Lr * (2 * |μ| / ς) +
        Lr * (2 * K_μZ / (ς * s)) := by linarith [mul_le_mul_of_nonneg_left hμZ_div hLr.le]
    rw [← mul_assoc]
    calc (s * (|μZ| * (σHat / ς))) * (A + Lr * (|μZ| / ς))
        ≤ (4 * K_μZ) * (Lr * (2 * K_σ / (ς * s) * K_u1) + Lr * (2 * |μ| / ς) +
          Lr * (2 * K_μZ / (ς * s))) := mul_le_mul hsμZ hAC (by positivity) (by positivity)
      _ ≤ 3 * (δ * c₀ / 32) := by linarith
  have h_mul_s := mul_le_mul_of_nonneg_left (hlhs_ge.trans hmain) hs_pos.le
  rw [mul_add] at h_mul_s
  exact le_of_mul_le_mul_left (show (c₀ / 4) * (s * |μ - μZ|) ≤ (c₀ / 4) * δ by linarith)
    (by positivity)

private lemma eventually_det_rate_bounds {ζ : (n : ℕ) → Finset (Fin n)} {lam : ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) {c₀ ς Lr δ K_σ K_cr K_μZ K_u2 K_u1 : ℝ}
    (hc₀ : 0 < c₀) (hς : 0 < ς) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      K_σ / √(n : ℝ) < ς / 2 ∧
      Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1) < c₀ / 8 ∧
      K_σ * (K_cr / √((ζ n).card : ℝ)) < δ * c₀ / 32 ∧
      K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (3 * c₀ / 2)) < δ * c₀ / 32 ∧
      K_σ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u2)) < δ * c₀ / 32 ∧
      K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (c₀ / 4)) < δ * c₀ / 32 ∧
      4 * K_μZ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1)) < δ * c₀ / 32 ∧
      4 * K_μZ * (Lr * (2 * K_μZ / (ς * √(n : ℝ)))) < δ * c₀ / 32 := by
  have h_inv_n : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h_inv_h : Tendsto (fun n : ℕ ↦ (√((ζ n).card : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hζ.tendsto_card_real)
  have h_scale {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (C ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, C * a n < ε := by
    have ht : Tendsto (fun n ↦ C * a n) atTop (𝓝 0) := by simpa using ha.const_mul C
    exact ht.eventually (gt_mem_nhds hε)
  have h0 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have h1 : ∀ᶠ n : ℕ in atTop, K_σ / √(n : ℝ) < ς / 2 :=
    (h_scale h_inv_n K_σ (ς / 2) (half_pos hς)).mono fun n hn ↦ by rwa [div_eq_mul_inv]
  have h2 : ∀ᶠ n : ℕ in atTop, Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1) < c₀ / 8 :=
    (h_scale h_inv_n (Lr * (2 * K_σ / ς * K_u1)) (c₀ / 8) (by positivity)).mono fun n hn ↦ by
      have heq : Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1) =
          Lr * (2 * K_σ / ς * K_u1) * (√(n : ℝ))⁻¹ := by ring
      rwa [heq]
  have h3 : ∀ᶠ n : ℕ in atTop, K_σ * (K_cr / √((ζ n).card : ℝ)) < δ * c₀ / 32 :=
    (h_scale h_inv_h (K_σ * K_cr) (δ * c₀ / 32) (by positivity)).mono fun n hn ↦ by
      have heq : K_σ * (K_cr / √((ζ n).card : ℝ)) =
          K_σ * K_cr * (√((ζ n).card : ℝ))⁻¹ := by ring
      rwa [heq]
  have h4 : ∀ᶠ n : ℕ in atTop, K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (3 * c₀ / 2)) < δ * c₀ / 32 :=
    (h_scale h_inv_n (K_σ * (2 * K_μZ / ς * (3 * c₀ / 2))) (δ * c₀ / 32) (by positivity)).mono
      fun n hn ↦ by
        have heq : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (3 * c₀ / 2)) =
            K_σ * (2 * K_μZ / ς * (3 * c₀ / 2)) * (√(n : ℝ))⁻¹ := by ring
        rwa [heq]
  have h5 : ∀ᶠ n : ℕ in atTop, K_σ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u2)) < δ * c₀ / 32 :=
    (h_scale h_inv_n (K_σ * (Lr * (2 * K_σ / ς * K_u2))) (δ * c₀ / 32) (by positivity)).mono
      fun n hn ↦ by
        have heq : K_σ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u2)) =
            K_σ * (Lr * (2 * K_σ / ς * K_u2)) * (√(n : ℝ))⁻¹ := by ring
        rwa [heq]
  have h6 : ∀ᶠ n : ℕ in atTop, K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (c₀ / 4)) < δ * c₀ / 32 :=
    (h_scale h_inv_n (K_σ * (2 * K_μZ / ς * (c₀ / 4))) (δ * c₀ / 32) (by positivity)).mono
      fun n hn ↦ by
        have heq : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (c₀ / 4)) =
            K_σ * (2 * K_μZ / ς * (c₀ / 4)) * (√(n : ℝ))⁻¹ := by ring
        rwa [heq]
  have h7 : ∀ᶠ n : ℕ in atTop, 4 * K_μZ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1)) < δ * c₀ / 32 :=
    (h_scale h_inv_n (4 * K_μZ * (Lr * (2 * K_σ / ς * K_u1))) (δ * c₀ / 32) (by positivity)).mono
      fun n hn ↦ by
        have heq : 4 * K_μZ * (Lr * (2 * K_σ / (ς * √(n : ℝ)) * K_u1)) =
            4 * K_μZ * (Lr * (2 * K_σ / ς * K_u1)) * (√(n : ℝ))⁻¹ := by ring
        rwa [heq]
  have h8 : ∀ᶠ n : ℕ in atTop, 4 * K_μZ * (Lr * (2 * K_μZ / (ς * √(n : ℝ)))) < δ * c₀ / 32 :=
    (h_scale h_inv_n (4 * K_μZ * (Lr * (2 * K_μZ / ς))) (δ * c₀ / 32) (by positivity)).mono
      fun n hn ↦ by
        have heq : 4 * K_μZ * (Lr * (2 * K_μZ / (ς * √(n : ℝ)))) =
            4 * K_μZ * (Lr * (2 * K_μZ / ς)) * (√(n : ℝ))⁻¹ := by ring
        rwa [heq]
  filter_upwards [h0, h1, h2, h3, h4, h5, h6, h7, h8] with n hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8
  exact ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩

private lemma pointwise_rate_step {ρ : ℝ → ℝ} {xStar ρStar ς c₀ δ K_mom K_σ K_cr K_μZ : ℝ}
    {L : ℝ≥0} (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hdiff2 : ContDiff ℝ 2 ρ)
    (hL_lip : LipschitzWith L (deriv (deriv ρ)))
    (hς : 0 < ς) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hK_mom : 0 < K_mom) (hK_σ : 0 < K_σ)
    (hK_μZ : 0 < K_μZ) {n : ℕ} (hn_ge1 : 1 ≤ n) {ζ : Finset (Fin n)} (hζ_ne : ζ.Nonempty)
    (hratio : (1 / 2 : ℝ) < (ζ.card : ℝ) / (n : ℝ)) (e : Fin n → ℝ) {σHat μ μZ : ℝ}
    (hμ_min : IsMinOn (sampleLoss ρ e σHat) Set.univ μ)
    (hμZ_min : IsMinOn (fun m ↦ ∑ i ∈ ζ, ρ ((0 + 1 * e i - m) / (1 * ς))) Set.univ μZ)
    (hω_cons : |μ| < min 1 (min (c₀ * ς / (32 * ((L : ℝ) + 1)))
      (min (δ * c₀ * ς / (128 * K_σ * ((L : ℝ) + 1) * (K_mom / ς ^ 2 + 1)))
        (δ * c₀ * ς / (512 * K_μZ * ((L : ℝ) + 1))))))
    (hω_mom : (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (e i) ^ 2 ≤ K_mom)
    (hω_σ : |√(n : ℝ) * (σHat - ς)| ≤ K_σ)
    (hω_cr : |(√(ζ.card : ℝ))⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) * (e i / ς)| ≤ K_cr)
    (hω_μZ : |√(ζ.card : ℝ) * μZ| ≤ K_μZ)
    (hω_out : ∀ j ∉ ζ, (2 + 2 * ς * xStar) ^ 2 < (e j) ^ 2)
    (hω_curv : |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (e i / ς) - c₀| < c₀ / 2)
    (hdet1 : K_σ / √(n : ℝ) < ς / 2)
    (hdet2 : ((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2 + 1)) < c₀ / 8)
    (hdet3 : K_σ * (K_cr / √(ζ.card : ℝ)) < δ * c₀ / 32)
    (hdet4 : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (3 * c₀ / 2)) < δ * c₀ / 32)
    (hdet5 : K_σ * (((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2))) < δ * c₀ / 32)
    (hdet6 : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (c₀ / 4)) < δ * c₀ / 32)
    (hdet7 : 4 * K_μZ * (((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2 + 1))) <
      δ * c₀ / 32)
    (hdet8 : 4 * K_μZ * (((L : ℝ) + 1) * (2 * K_μZ / (ς * √(n : ℝ)))) < δ * c₀ / 32) :
    √(n : ℝ) * |μ - μZ| ≤ δ := by
  let K_u2 : ℝ := K_mom / ς ^ 2; let K_u1 : ℝ := K_u2 + 1; let Lr : ℝ := (L : ℝ) + 1
  have hK_u1 : 0 < K_u1 := by positivity
  have hLr : 0 < Lr := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge1
  have hh_pos : (0 : ℝ) < ζ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hζ_ne)
  have hh_gt_half_n : (n : ℝ) / 2 < (ζ.card : ℝ) := by
    have := (lt_div_iff₀ hn_pos).mp hratio; linarith
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_h_pos : 0 < √(ζ.card : ℝ) := Real.sqrt_pos.mpr hh_pos
  have hsqrt_ratio_le : √(n : ℝ) / √(ζ.card : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hsqrt_h_pos]
    have h1 := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (2 * √(ζ.card : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hh_pos.le]; linarith)
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hσ_diff : |ς - σHat| ≤ K_σ / √(n : ℝ) := by
    rw [abs_sub_comm]
    exact (le_div_iff₀' hsqrt_n_pos).mpr
      (by simpa only [abs_mul, abs_of_pos hsqrt_n_pos] using hω_σ)
  have hσ_close := hσ_diff.trans_lt hdet1
  have hσ_lo : ς / 2 < σHat := by linarith [(abs_lt.mp hσ_close).2]
  have hσ_pos : 0 < σHat := (half_pos hς).trans hσ_lo
  have hσ_hi : σHat < 2 * ς := by linarith [(abs_lt.mp hσ_close).1]
  have hfoc_μ : ∑ i ∈ ζ, deriv ρ ((e i - μ) / σHat) = 0 := by
    refine sum_deriv_eq_zero_of_isLocalMin (hdiff2.differentiable (by decide)) ζ e hσ_pos.ne'
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        fun m hm ↦ ?_)
    have hμ_le1 : |μ| ≤ 1 := hω_cons.le.trans (min_le_left _ _)
    have hm_le2 : |m| ≤ 2 := by
      rw [Metric.mem_ball, Real.dist_eq] at hm; linarith [abs_sub_abs_le_abs_sub m μ]
    have hout_σ (j : Fin n) (hj : j ∉ ζ) : (2 + σHat * xStar) ^ 2 < (e j) ^ 2 :=
      (pow_le_pow_left₀ (by positivity [hρ.xStar_pos]) (by nlinarith [hρ.xStar_pos]) 2).trans_lt
        (hω_out j hj)
    have hL_μ := sampleLoss_eq_good_add_outlier_const hρ e hσ_pos (by linarith : |μ| ≤ 2) hout_σ
    have hL_m := sampleLoss_eq_good_add_outlier_const hρ e hσ_pos hm_le2 hout_σ
    have hle : sampleLoss ρ e σHat μ ≤ sampleLoss ρ e σHat m := hμ_min (Set.mem_univ m)
    rw [hL_μ, hL_m] at hle; linarith
  have hfoc_μZ : ∑ i ∈ ζ, deriv ρ ((e i - μZ) / ς) = 0 :=
    sum_deriv_eq_zero_of_isLocalMin (hdiff2.differentiable (by decide)) ζ e hς.ne'
      ((by simpa only [zero_add, one_mul] using hμZ_min :
        IsMinOn (fun m ↦ ∑ i ∈ ζ, ρ ((e i - m) / ς)) Set.univ μZ).isLocalMin Filter.univ_mem)
  have hmain_Lr := mvt_diff_inequality_avg hdiff2 hL_lip (by dsimp [Lr]; linarith : (L : ℝ) ≤ Lr)
    ζ hζ_ne e hς hσ_pos hfoc_μ hfoc_μZ
  dsimp only at hmain_Lr
  have hu2_hi : (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (e i / ς) ^ 2 ≤ K_u2 := by
    have heq : (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (e i / ς) ^ 2 =
        ((ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (e i) ^ 2) / ς ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]; ring
    rw [heq]; exact div_le_div_of_nonneg_right hω_mom (sq_nonneg ς)
  have habs_le_sq_add_one (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
    have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h3 : (|x| - 1) ^ 2 = |x| ^ 2 - 2 * |x| + 1 := by ring
    linarith [abs_nonneg x]
  have hu1_hi : (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, |e i / ς| ≤ K_u1 := by
    have h1 : ∑ i ∈ ζ, |e i / ς| ≤ ∑ i ∈ ζ, ((e i / ς) ^ 2 + 1) :=
      Finset.sum_le_sum fun i _ ↦ habs_le_sq_add_one (e i / ς)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
    rw [mul_add, inv_mul_cancel₀ hh_pos.ne'] at h2; dsimp [K_u1]; linarith
  have hη_1 : Lr * (2 * |μ| / ς) < c₀ / 8 := by
    have h1 : |μ| < c₀ * ς / (32 * Lr) :=
      hω_cons.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Lr * (2 * (c₀ * ς / (32 * Lr)) / ς) = c₀ / 16 := by
      field_simp [hς.ne', hLr.ne']; ring
    have h3 : Lr * (2 * |μ| / ς) < Lr * (2 * (c₀ * ς / (32 * Lr)) / ς) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hς) hLr
    linarith
  have hδc : 0 < δ * c₀ := mul_pos hδ hc₀
  have hη_2 : K_σ * (Lr * (2 * |μ| / ς) * K_u1) < δ * c₀ / 32 := by
    have h1 : |μ| < δ * c₀ * ς / (128 * K_σ * Lr * K_u1) :=
      hω_cons.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : K_σ * (Lr * (2 * (δ * c₀ * ς / (128 * K_σ * Lr * K_u1)) / ς) * K_u1) =
        δ * c₀ / 64 := by field_simp [hς.ne', hK_σ.ne', hLr.ne', hK_u1.ne']; ring
    have h3 : K_σ * (Lr * (2 * |μ| / ς) * K_u1) <
        K_σ * (Lr * (2 * (δ * c₀ * ς / (128 * K_σ * Lr * K_u1)) / ς) * K_u1) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (by linarith) hς) hLr) hK_u1) hK_σ
    linarith
  have hη_3 : 4 * K_μZ * (Lr * (2 * |μ| / ς)) < δ * c₀ / 32 := by
    have h1 : |μ| < δ * c₀ * ς / (512 * K_μZ * Lr) :=
      hω_cons.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : 4 * K_μZ * (Lr * (2 * (δ * c₀ * ς / (512 * K_μZ * Lr)) / ς)) = δ * c₀ / 64 := by
      field_simp [hς.ne', hK_μZ.ne', hLr.ne']; ring
    have h3 : 4 * K_μZ * (Lr * (2 * |μ| / ς)) <
        4 * K_μZ * (Lr * (2 * (δ * c₀ * ς / (512 * K_μZ * Lr)) / ς)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (by linarith) hς) hLr) (by positivity)
    linarith
  exact algebraic_rate_bound hc₀ hς hLr hK_σ hK_μZ hsqrt_n_pos hh_pos hsqrt_ratio_le
    hσ_diff hσ_lo hσ_hi (by linarith [(abs_lt.mp hω_curv).1])
    (abs_le.mpr ⟨by linarith [(abs_lt.mp hω_curv).1], by linarith [(abs_lt.mp hω_curv).2]⟩)
    hω_cr (by simpa only [abs_mul, abs_of_pos hsqrt_h_pos] using hω_μZ) hu2_hi hu1_hi
    (mul_nonneg (inv_nonneg.mpr hh_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hh_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    hη_1 hη_2 hη_3 hdet2 hdet3 hdet4 hdet5 hdet6 hdet7 hdet8 hmain_Lr

private lemma union_bound_seven {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : Set α} {γ : ℝ}
    (h1 : μ.real A₁ᶜ < γ / 7) (h2 : μ.real A₂ᶜ < γ / 7) (h3 : μ.real A₃ᶜ < γ / 7)
    (h4 : μ.real A₄ᶜ < γ / 7) (h5 : μ.real A₅ᶜ < γ / 7) (h6 : μ.real A₆ᶜ < γ / 7)
    (h7 : μ.real A₇ᶜ < γ / 7) :
    μ.real (A₁ ∩ A₂ ∩ A₃ ∩ A₄ ∩ A₅ ∩ A₆ ∩ A₇)ᶜ < γ := by
  have hsub : (A₁ ∩ A₂ ∩ A₃ ∩ A₄ ∩ A₅ ∩ A₆ ∩ A₇)ᶜ ⊆
      A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ ∪ A₅ᶜ ∪ A₆ᶜ ∪ A₇ᶜ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and] at hω ⊢; tauto
  have u1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have u2 := measureReal_union_le (μ := μ) (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ ∪ A₅ᶜ) A₆ᶜ
  have u3 := measureReal_union_le (μ := μ) (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ ∪ A₄ᶜ) A₅ᶜ
  have u4 := measureReal_union_le (μ := μ) (A₁ᶜ ∪ A₂ᶜ ∪ A₃ᶜ) A₄ᶜ
  have u5 := measureReal_union_le (μ := μ) (A₁ᶜ ∪ A₂ᶜ) A₃ᶜ
  have u6 := measureReal_union_le (μ := μ) A₁ᶜ A₂ᶜ
  linarith

private lemma exists_good_set_rate_at_n
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {n : ℕ} {ε : Ω₀ → Fin n → ℝ} {σHat μZ : Ω₀ → ℝ} {ζ : Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ς c₀ δ γ K_mom K_σ K_cr K_μZ : ℝ} {L : ℝ≥0}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hdiff2 : ContDiff ℝ 2 ρ)
    (hL_lip : LipschitzWith L (deriv (deriv ρ))) (hcont2 : Continuous (deriv (deriv ρ)))
    (hε_meas : Measurable ε) (hσ_meas : Measurable σHat) (hμZ_meas : Measurable μZ)
    (hς : 0 < ς) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hK_mom : 0 < K_mom) (hK_σ : 0 < K_σ)
    (hK_μZ : 0 < K_μZ) (hn_ge1 : 1 ≤ n) (hζ_ne : ζ.Nonempty)
    (hratio : (1 / 2 : ℝ) < (ζ.card : ℝ) / (n : ℝ))
    (hμZ_min : ∀ ω, IsMinOn (fun m ↦ ∑ i ∈ ζ, ρ ((0 + 1 * ε ω i - m) / (1 * ς))) Set.univ (μZ ω))
    {S_cons : Set Ω₀} (hS_cons_meas : MeasurableSet S_cons)
    (hS_cons_prob : 1 - γ / 7 < P₀.real S_cons)
    (hS_cons_close : ∀ ω ∈ S_cons, ∀ μ : ℝ,
      IsMinOn (sampleLoss ρ (fun i ↦ 0 + 1 * ε ω i) (σHat ω)) Set.univ μ →
        |μ - 0| < min 1 (min (c₀ * ς / (32 * ((L : ℝ) + 1)))
          (min (δ * c₀ * ς / (128 * K_σ * ((L : ℝ) + 1) * (K_mom / ς ^ 2 + 1)))
            (δ * c₀ * ς / (512 * K_μZ * ((L : ℝ) + 1))))))
    (hmom_n : P₀.real {ω | K_mom < |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (ε ω i) ^ 2|} < γ / 7)
    (hσ_n : P₀.real {ω | K_σ < |√(n : ℝ) * (σHat ω - ς)|} < γ / 7)
    (hcr_n : P₀.real {ω | K_cr < |(√(ζ.card : ℝ))⁻¹ * ∑ i ∈ ζ,
      deriv (deriv ρ) (ε ω i / ς) * (ε ω i / ς)|} < γ / 7)
    (hμZ_n : P₀.real {ω | K_μZ < |√(ζ.card : ℝ) * μZ ω|} < γ / 7)
    (hM_n : P₀.real {ω | ∃ j ∉ ζ, (ε ω j) ^ 2 ≤ (2 + 2 * ς * xStar) ^ 2} < γ / 7)
    (hcurv_n : P₀.real {ω | c₀ / 2 ≤ |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ,
      deriv (deriv ρ) (ε ω i / ς) - c₀|} < γ / 7)
    (hdet1 : K_σ / √(n : ℝ) < ς / 2)
    (hdet2 : ((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2 + 1)) < c₀ / 8)
    (hdet3 : K_σ * (K_cr / √(ζ.card : ℝ)) < δ * c₀ / 32)
    (hdet4 : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (3 * c₀ / 2)) < δ * c₀ / 32)
    (hdet5 : K_σ * (((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2))) < δ * c₀ / 32)
    (hdet6 : K_σ * ((2 * K_μZ / (ς * √(n : ℝ))) * (c₀ / 4)) < δ * c₀ / 32)
    (hdet7 : 4 * K_μZ * (((L : ℝ) + 1) * (2 * K_σ / (ς * √(n : ℝ)) * (K_mom / ς ^ 2 + 1))) <
      δ * c₀ / 32)
    (hdet8 : 4 * K_μZ * (((L : ℝ) + 1) * (2 * K_μZ / (ς * √(n : ℝ)))) < δ * c₀ / 32) :
    ∃ S : Set Ω₀, MeasurableSet S ∧ 1 - γ < P₀.real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε ω) (σHat ω)) Set.univ μ →
        √(n : ℝ) * |μ - μZ ω| ≤ δ := by
  let E_mom : Set Ω₀ := {ω | (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (ε ω i) ^ 2 ≤ K_mom}
  let E_σ : Set Ω₀ := {ω | |√(n : ℝ) * (σHat ω - ς)| ≤ K_σ}
  let E_cr : Set Ω₀ := {ω | |(√(ζ.card : ℝ))⁻¹ * ∑ i ∈ ζ,
    deriv (deriv ρ) (ε ω i / ς) * (ε ω i / ς)| ≤ K_cr}
  let E_μZ : Set Ω₀ := {ω | |√(ζ.card : ℝ) * μZ ω| ≤ K_μZ}
  let E_out : Set Ω₀ := {ω | ∀ j ∉ ζ, (2 + 2 * ς * xStar) ^ 2 < (ε ω j) ^ 2}
  let E_curv : Set Ω₀ := {ω | |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, deriv (deriv ρ) (ε ω i / ς) - c₀| < c₀ / 2}
  have hε_i (i : Fin n) : Measurable (fun ω ↦ ε ω i) := (measurable_pi_apply i).comp hε_meas
  have hE_mom_m : MeasurableSet E_mom := by
    have hm : Measurable (fun ω ↦ (ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ, (ε ω i) ^ 2) :=
      (Finset.measurable_sum ζ fun i _ ↦ (hε_i i).pow_const 2).const_mul _
    exact measurableSet_le hm measurable_const
  have hE_σ_m : MeasurableSet E_σ := by
    have hm : Measurable (fun ω ↦ |√(n : ℝ) * (σHat ω - ς)|) :=
      continuous_abs.measurable.comp ((hσ_meas.sub_const ς).const_mul (√(n : ℝ)))
    exact measurableSet_le hm measurable_const
  have hE_cr_m : MeasurableSet E_cr := by
    have hterm (i : Fin n) : Measurable (fun ω ↦ deriv (deriv ρ) (ε ω i / ς) * (ε ω i / ς)) :=
      (hcont2.measurable.comp ((hε_i i).div_const ς)).mul ((hε_i i).div_const ς)
    have hm : Measurable (fun ω ↦ |(√(ζ.card : ℝ))⁻¹ * ∑ i ∈ ζ,
        deriv (deriv ρ) (ε ω i / ς) * (ε ω i / ς)|) :=
      continuous_abs.measurable.comp ((Finset.measurable_sum ζ fun i _ ↦ hterm i).const_mul _)
    exact measurableSet_le hm measurable_const
  have hE_μZ_m : MeasurableSet E_μZ := by
    have hm : Measurable (fun ω ↦ |√(ζ.card : ℝ) * μZ ω|) :=
      continuous_abs.measurable.comp (hμZ_meas.const_mul _)
    exact measurableSet_le hm measurable_const
  have hE_out_m : MeasurableSet E_out := by
    have heq : E_out = ⋂ (j : Fin n) (_ : j ∉ ζ), {ω | (2 + 2 * ς * xStar) ^ 2 < (ε ω j) ^ 2} := by
      ext ω; simp [E_out]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const ((hε_i j).pow_const 2)
  have hE_curv_m : MeasurableSet E_curv := by
    have hterm (i : Fin n) : Measurable (fun ω ↦ deriv (deriv ρ) (ε ω i / ς)) :=
      hcont2.measurable.comp ((hε_i i).div_const ς)
    have hm : Measurable (fun ω ↦ |(ζ.card : ℝ)⁻¹ * ∑ i ∈ ζ,
        deriv (deriv ρ) (ε ω i / ς) - c₀|) :=
      continuous_abs.measurable.comp
        (((Finset.measurable_sum ζ fun i _ ↦ hterm i).const_mul _).sub_const c₀)
    exact measurableSet_lt hm measurable_const
  let S : Set Ω₀ := S_cons ∩ E_mom ∩ E_σ ∩ E_cr ∩ E_μZ ∩ E_out ∩ E_curv
  have hS_meas : MeasurableSet S := (((((hS_cons_meas.inter hE_mom_m).inter hE_σ_m).inter
    hE_cr_m).inter hE_μZ_m).inter hE_out_m).inter hE_curv_m
  have hS_compl : P₀.real Sᶜ < γ := by
    refine union_bound_seven (compl_lt_of_one_sub_lt' hS_cons_meas hS_cons_prob) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (measureReal_mono fun ω hω ↦ by
        simp only [E_mom, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        exact hω.trans_le (le_abs_self _)).trans_lt hmom_n
    · rwa [show E_σᶜ = {ω | K_σ < |√(n : ℝ) * (σHat ω - ς)|} by ext ω; simp [E_σ]]
    · rwa [show E_crᶜ = {ω | K_cr < |(√(ζ.card : ℝ))⁻¹ * ∑ i ∈ ζ,
        deriv (deriv ρ) (ε ω i / ς) * (ε ω i / ς)|} by ext ω; simp [E_cr]]
    · rwa [show E_μZᶜ = {ω | K_μZ < |√(ζ.card : ℝ) * μZ ω|} by ext ω; simp [E_μZ]]
    · rwa [show E_outᶜ = {ω | ∃ j ∉ ζ, (ε ω j) ^ 2 ≤ (2 + 2 * ς * xStar) ^ 2} by
        ext ω; simp [E_out]]
    · rwa [show E_curvᶜ = {ω | c₀ / 2 ≤ |(ζ.card : ℝ)⁻¹ *
        ∑ i ∈ ζ, deriv (deriv ρ) (ε ω i / ς) - c₀|} by ext ω; simp [E_curv]]
  refine ⟨S, hS_meas, one_sub_lt_of_compl_lt' hS_meas hS_compl,
    fun ω ⟨⟨⟨⟨⟨⟨hω_cons, hω_mom⟩, hω_σ⟩, hω_cr⟩, hω_μZ⟩, hω_out⟩, hω_curv⟩ μ hμ_min ↦ ?_⟩
  have hμ_lt := hS_cons_close ω hω_cons μ (by simpa only [zero_add, one_mul] using hμ_min)
  rw [sub_zero] at hμ_lt
  exact pointwise_rate_step hρ hdiff2 hL_lip hς hc₀ hδ hK_mom hK_σ hK_μZ hn_ge1 hζ_ne
    hratio (ε ω) hμ_min (hμZ_min ω) hμ_lt hω_mom hω_σ hω_cr hω_μZ hω_out hω_curv
    hdet1 hdet2 hdet3 hdet4 hdet5 hdet6 hdet7 hdet8

private lemma curv_avg_tendstoInProb [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {ς lam M₂ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hζ : IsContaminationIndexSeq ζ lam)
    (hcont2 : Continuous (deriv (deriv ρ))) (hbound2 : ∀ x : ℝ, |deriv (deriv ρ) x| ≤ M₂)
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n)) :
    TendstoInProb P (fun n ω ↦ ((ζ n).card : ℝ)⁻¹ * ∑ i ∈ ζ n, deriv (deriv ρ) (ε n ω i / ς))
      (∫ x, deriv (deriv ρ) (x / ς) ∂Q) := by
  have hcurv_meas : Measurable (fun x : ℝ ↦ deriv (deriv ρ) (x / ς)) :=
    (hcont2.comp (continuous_id.div_const ς)).measurable
  have hcurv_Lp : MemLp (fun x : ℝ ↦ deriv (deriv ρ) (x / ς)) 2 Q :=
    MemLp.of_bound hcurv_meas.aestronglyMeasurable M₂ (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hbound2 (x / ς))
  exact chebyshev_iid_avg_tendstoInProb (f := fun x : ℝ ↦ deriv (deriv ρ) (x / ς))
    hζ hind hlaw hcurv_meas hcurv_Lp

private lemma cross_sqrt_sum_boundedInProb [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {ς lam : ℝ} {Q : Measure ℝ}
    (hζ : IsContaminationIndexSeq ζ lam) (hcont2 : Continuous (deriv (deriv ρ)))
    (hind : ∀ n, iIndepFun (fun (i : ζ n) ω ↦ ε n ω i.1) (P n))
    (hlaw : ∀ n (i : ζ n), HasLaw (fun ω ↦ ε n ω i.1) Q (P n))
    (hcross_Lp : MemLp (fun x ↦ x * deriv (deriv ρ) (x / ς)) 2 Q)
    (hcross_zero : ∫ x, x * deriv (deriv ρ) (x / ς) ∂Q = 0) :
    BoundedInProb P (fun n ω ↦ (√((ζ n).card : ℝ))⁻¹ *
      ∑ i ∈ ζ n, deriv (deriv ρ) (ε n ω i / ς) * (ε n ω i / ς)) := by
  have hcurv_meas : Measurable (fun x : ℝ ↦ deriv (deriv ρ) (x / ς)) :=
    hcont2.measurable.comp (measurable_id.div_const ς)
  have hbase := (chebyshev_iid_sqrt_sum_boundedInProb hζ hind hlaw
    (measurable_id.mul hcurv_meas) hcross_Lp hcross_zero).const_mul ς⁻¹
  refine hbase.mono_abs fun n ω ↦ le_of_eq (congrArg abs ?_)
  calc (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, deriv (deriv ρ) (ε n ω i / ς) * (ε n ω i / ς)
      = (√((ζ n).card : ℝ))⁻¹ * ∑ i ∈ ζ n, ς⁻¹ * (ε n ω i * deriv (deriv ρ) (ε n ω i / ς)) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ς⁻¹ * ((√((ζ n).card : ℝ))⁻¹ *
          ∑ i ∈ ζ n, ε n ω i * deriv (deriv ρ) (ε n ω i / ς)) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ ς⁻¹, mul_assoc]

private lemma muHatZeta_sqrt_boundedInProb [∀ n, IsProbabilityMeasure (P n)]
    {ζ : (n : ℕ) → Finset (Fin n)} {Vς : ℝ} (hVς : 0 < Vς)
    {μHatZeta : (n : ℕ) → Ω n → ℝ} (hμZ_meas : ∀ n, Measurable (μHatZeta n))
    (hμZ_clt : TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - 0)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς)))) :
    BoundedInProb P (fun n ω ↦ √((ζ n).card : ℝ) * μHatZeta n ω) := by
  have hV_ne : Real.toNNReal (1 ^ 2 * Vς) ≠ 0 := by
    rw [one_pow, one_mul, ne_eq, Real.toNNReal_eq_zero]; linarith
  have heq : (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - 0)) =
      fun n ω ↦ √((ζ n).card : ℝ) * μHatZeta n ω := by ext n ω; rw [sub_zero]
  rw [heq] at hμZ_clt
  exact boundedInProb_of_tendstoInDistribution_gaussian hV_ne
    (fun n ↦ (hμZ_meas n).const_mul _) hμZ_clt

private lemma mEstimator_asymptotically_normal_normalized_part1
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar ς lam Vς : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hζ : IsContaminationIndexSeq ζ lam)
    (hlam : 1 / (2 - rhoTilde ς / ρStar) < lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ 1 ς rhoTilde)
    (hcons : IsAssumpConsistency P ε ζ ρ 0 1 ς)
    (hdist : IsAssumpDistribution P ε σHat ζ ρ 0 1 ς Vς)
    {μHatZeta : (n : ℕ) → Ω n → ℝ} (hμZ_meas : ∀ n, Measurable (μHatZeta n))
    (hμZ_min : ∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς)))
      Set.univ (μHatZeta n ω))
    (hμZ_clt : TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - 0)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς)))) :
    ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧
      ∀ ω ∈ S, ∀ μ : ℝ, IsMinOn (sampleLoss ρ (ε n ω) (σHat n ω)) Set.univ μ →
        √(n : ℝ) * |μ - μHatZeta n ω| ≤ δ := by
  have hς : 0 < ς := hbdd.1
  have hsep := hdist.isWellSeparatedSampleLoss hρ zero_lt_one hζ hbdd
  have hcons_part1 := (mEstimator_consistent_of_wellSeparated 0 hρ zero_lt_one hζ hlam
    hε_meas hσ_meas hbdd hcons hsep).1
  obtain ⟨hVς, hσ_rate0, ⟨Q, hQ_prob, hind, hlaw, _, hc₀_pos, hcross_Lp, hcross_zero⟩,
    ⟨hdiff2, ⟨L, hL_lip⟩⟩, _⟩ := isAssumpDistribution_iff.mp hdist
  obtain ⟨_, ⟨M₂, _, hbound2⟩⟩ := exists_abs_deriv_bounds_redescending hρ hdiff2
  have hcont2 : Continuous (deriv (deriv ρ)) := hL_lip.continuous
  have hcurv_tend := curv_avg_tendstoInProb (ς := ς) hζ hcont2 hbound2 hind hlaw
  have hcross_bdd := cross_sqrt_sum_boundedInProb hζ hcont2 hind hlaw hcross_Lp hcross_zero
  have hμZ_sqrt_bdd := muHatZeta_sqrt_boundedInProb hVς hμZ_meas hμZ_clt
  have hσ_rate : BoundedInProb P (fun (n : ℕ) ω ↦ √(n : ℝ) * (σHat n ω - ς)) := by
    have heq : (fun (n : ℕ) ω ↦ √(n : ℝ) * (σHat n ω / 1 - ς)) =
        fun (n : ℕ) ω ↦ √(n : ℝ) * (σHat n ω - ς) := by ext n ω; rw [div_one]
    rwa [heq] at hσ_rate0
  set c₀ : ℝ := ∫ x, deriv (deriv ρ) (x / ς) ∂Q
  obtain ⟨hout_tend, _, _⟩ := isAssumpConsistency_iff.mp hcons
  intro δ hδ γ hγ
  obtain ⟨K_mom, hK_mom, hn_mom⟩ :=
    boundedInProb_iff_lt_measureReal.mp hbdd.2.2.1 (γ / 7) (by positivity)
  obtain ⟨K_σ, hK_σ, hn_σ⟩ := boundedInProb_iff_lt_measureReal.mp hσ_rate (γ / 7) (by positivity)
  obtain ⟨K_cr, _, hn_cr⟩ := boundedInProb_iff_lt_measureReal.mp hcross_bdd (γ / 7) (by positivity)
  obtain ⟨K_μZ, hK_μZ, hn_μZ⟩ :=
    boundedInProb_iff_lt_measureReal.mp hμZ_sqrt_bdd (γ / 7) (by positivity)
  have hη_pos : 0 < min 1 (min (c₀ * ς / (32 * ((L : ℝ) + 1)))
      (min (δ * c₀ * ς / (128 * K_σ * ((L : ℝ) + 1) * (K_mom / ς ^ 2 + 1)))
        (δ * c₀ * ς / (512 * K_μZ * ((L : ℝ) + 1))))) := by positivity
  obtain ⟨n_cons, hn_cons⟩ := hcons_part1 _ hη_pos (γ / 7) (by positivity)
  obtain ⟨n_ne, hn_ne⟩ := eventually_atTop.mp hζ.eventually_nonempty
  obtain ⟨n_rat, hn_rat⟩ := eventually_atTop.mp
    (hζ.tendsto_ratio.eventually (lt_mem_nhds hζ.lam_gt_half))
  obtain ⟨n_det, hn_det⟩ := eventually_atTop.mp (eventually_det_rate_bounds hζ (Lr := (L : ℝ) + 1)
    (K_σ := K_σ) (K_cr := K_cr) (K_μZ := K_μZ) (K_u2 := K_mom / ς ^ 2)
    (K_u1 := K_mom / ς ^ 2 + 1) hc₀_pos hς hδ)
  obtain ⟨n_mom, hn_mom'⟩ := eventually_atTop.mp hn_mom
  obtain ⟨n_σ, hn_σ'⟩ := eventually_atTop.mp hn_σ
  obtain ⟨n_cr, hn_cr'⟩ := eventually_atTop.mp hn_cr
  obtain ⟨n_μZ, hn_μZ'⟩ := eventually_atTop.mp hn_μZ
  obtain ⟨n_M, hn_M'⟩ := eventually_atTop.mp ((tendsto_measureReal_zero'
    (hout_tend ((2 + 2 * ς * xStar) ^ 2))).eventually (gt_mem_nhds (by positivity : 0 < γ / 7)))
  obtain ⟨n_curv, hn_curv'⟩ := eventually_atTop.mp ((tendstoInProb_iff_measureReal.mp hcurv_tend
    (c₀ / 2) (half_pos hc₀_pos)).eventually (gt_mem_nhds (by positivity : 0 < γ / 7)))
  let A : ℕ := max (max n_cons n_ne) (max n_rat n_det)
  let B : ℕ := max (max n_mom n_σ) (max n_cr (max n_μZ (max n_M n_curv)))
  refine ⟨max A B, fun n hn ↦ ?_⟩
  have hA : A ≤ n := (le_max_left A B).trans hn
  have hB : B ≤ n := (le_max_right A B).trans hn
  have h1 : n_cons ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have h2 : n_ne ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have h3 : n_rat ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have h4 : n_det ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  have h5 : n_mom ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have h6 : n_σ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have h7 : n_cr ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have h8 : n_μZ ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
  have h9 : n_M ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB)))
  have h10 : n_curv ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB)))
  obtain ⟨S_cons, hS_cons_meas, hS_cons_prob, hS_cons_close⟩ := hn_cons n h1
  obtain ⟨hn_ge1, hdet1, hdet2, hdet3, hdet4, hdet5, hdet6, hdet7, hdet8⟩ := hn_det n h4
  exact exists_good_set_rate_at_n hρ hdiff2 hL_lip hcont2 (hε_meas n) (hσ_meas n) (hμZ_meas n)
    hς hc₀_pos hδ hK_mom hK_σ hK_μZ hn_ge1 (hn_ne n h2) (hn_rat n h3) (hμZ_min n)
    hS_cons_meas hS_cons_prob hS_cons_close (hn_mom' n h5) (hn_σ' n h6)
    (hn_cr' n h7) (hn_μZ' n h8) (hn_M' n h9) (hn_curv' n h10)
    hdet1 hdet2 hdet3 hdet4 hdet5 hdet6 hdet7 hdet8

end NormalityHelpers

/-! ### Theorem 3.3: Asymptotic Distribution -/

section AsymptoticDistribution

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}

/-- Asymptotic Distribution Theorem: under `IsMEstimatorLoss`
with `ψStar = 0`, `lam > 1 / (2 - rhoTilde ς / ρStar)`, `IsAssumpBoundedness`,
`IsAssumpConsistency`, and `IsAssumpDistribution`, every sample M-estimator minimizer lies within
`o_p(n⁻¹/²)` of the oracle minimizer `μHatZeta` on high-probability measurable sets, and there
exists a measurable minimizer sequence `μHat` such that `√|ζ n| * (μHat n - μ₀)` converges in
distribution to `N(0, σ₀^2 * Vς)`. -/
theorem mEstimator_asymptotically_normal
    [∀ n, IsProbabilityMeasure (P n)]
    {ε : (n : ℕ) → Ω n → Fin n → ℝ} {σHat : (n : ℕ) → Ω n → ℝ}
    {ζ : (n : ℕ) → Finset (Fin n)} {ρ : ℝ → ℝ}
    {xStar ρStar : ℝ} (μ₀ : ℝ) {σ₀ ς lam Vς : ℝ} {rhoTilde : ℝ → ℝ}
    (hρ : IsMEstimatorLoss ρ xStar ρStar 0) (hσ₀ : 0 < σ₀)
    (hζ : IsContaminationIndexSeq ζ lam) (hlam : 1 / (2 - rhoTilde ς / ρStar) < lam)
    (hε_meas : ∀ n, Measurable (ε n)) (hσ_meas : ∀ n, Measurable (σHat n))
    (hbdd : IsAssumpBoundedness P ε σHat ζ ρ σ₀ ς rhoTilde)
    (hcons : IsAssumpConsistency P ε ζ ρ μ₀ σ₀ ς)
    (hdist : IsAssumpDistribution P ε σHat ζ ρ μ₀ σ₀ ς Vς) :
    (∃ μHatZeta : (n : ℕ) → Ω n → ℝ,
      (∀ n, Measurable (μHatZeta n)) ∧
      (∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς)))
        Set.univ (μHatZeta n ω)) ∧
      TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) atTop
        (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))) ∧
      ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
        MeasurableSet S ∧ 1 - γ < (P n).real S ∧
        ∀ ω ∈ S, ∀ μ : ℝ,
          IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
            √(n : ℝ) * |μ - μHatZeta n ω| ≤ δ) ∧
    (∃ μHat : (n : ℕ) → Ω n → ℝ,
      (∀ n, 1 ≤ n → Measurable (μHat n)) ∧
      (∀ n, 1 ≤ n → ∀ ω,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω)) ∧
      TendstoInDistribution (fun n ω ↦ √((ζ n).card : ℝ) * (μHat n ω - μ₀)) atTop
        (id : ℝ → ℝ) P (gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς)))) := by
  obtain ⟨hVς, hσ_rate, hQ, hdiff2, ⟨μHatZeta, hμZ_meas, hμZ_min, hμZ_clt, hμZ_uniq⟩⟩ :=
    isAssumpDistribution_iff.mp hdist
  let νHatZeta : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (μHatZeta n ω - μ₀) / σ₀
  have hνZ_meas : ∀ n, Measurable (νHatZeta n) := fun n ↦ ((hμZ_meas n).sub_const μ₀).div_const σ₀
  have hνZ_min : ∀ n ω, IsMinOn (fun m ↦ ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς)))
      Set.univ (νHatZeta n ω) := fun n ω m _ ↦ by
    change ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - νHatZeta n ω) / (1 * ς)) ≤
      ∑ i ∈ ζ n, ρ ((0 + 1 * ε n ω i - m) / (1 * ς))
    simp only [zero_add, one_mul]
    have h1 : ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - μHatZeta n ω) / (σ₀ * ς)) ≤
        ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * m)) / (σ₀ * ς)) :=
      hμZ_min n ω (Set.mem_univ (μ₀ + σ₀ * m))
    rw [good_sum_affine_eq' _ _ _ _ hσ₀.ne', good_sum_affine_eq' _ _ _ _ hσ₀.ne',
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
    rw [show (fun n ω ↦ √((ζ n).card : ℝ) * (νHatZeta n ω - 0)) =
        fun n ω ↦ (√((ζ n).card : ℝ) * (μHatZeta n ω - μ₀)) / σ₀ by ext n ω; dsimp [νHatZeta]; ring]
    refine ⟨hdiv.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 (Real.toNNReal (σ₀ ^ 2 * Vς))).map (fun x ↦ x / σ₀),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 (Real.toNNReal (1 ^ 2 * Vς))).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        simp only [ProbabilityMeasure.coe_mk, Measure.map_id]; exact hlaw.map_eq)
    exact hlim_eq ▸ hdiv.tendsto
  have hbdd_norm : IsAssumpBoundedness P ε (fun n ω ↦ σHat n ω / σ₀) ζ ρ 1 ς rhoTilde := by
    obtain ⟨hς, hσ_tend, hC, hrest⟩ := isAssumpBoundedness_iff.mp hbdd
    have hσ' : TendstoInProb P (fun n ω ↦ σHat n ω / σ₀) (ς * 1) := by
      simpa only [inv_mul_eq_div, mul_left_comm σ₀⁻¹ ς σ₀, inv_mul_cancel₀ hσ₀.ne', mul_one] using
        hσ_tend.const_mul σ₀⁻¹
    exact isAssumpBoundedness_iff.mpr ⟨hς, hσ', hC, hrest⟩
  have hcons_norm : IsAssumpConsistency P ε ζ ρ 0 1 ς := by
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
      rw [good_sum_affine_eq' _ _ _ _ hσ₀.ne', good_sum_affine_eq' _ _ _ _ hσ₀.ne',
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
    · rintro ⟨ν, hν_min, hν_ge⟩
      refine ⟨μ₀ + σ₀ * ν, fun m _ ↦ ?_, by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ₀]
        exact mul_le_mul_of_nonneg_left hν_ge hσ₀.le⟩
      change ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * ν)) / (σ₀ * ς)) ≤
        ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))
      rw [good_sum_affine_eq' _ _ _ _ hσ₀.ne', good_sum_affine_eq' _ _ _ _ hσ₀.ne',
        add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']
      exact hν_min (Set.mem_univ ((m - μ₀) / σ₀))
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
          rw [good_sum_affine_eq' _ _ _ _ hσ₀.ne', good_sum_affine_eq' _ _ _ _ hσ₀.ne',
            add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne'] at h1; exact h1
        · dsimp only [νHatZeta]
          rw [← sub_div, show μ - μ₀ - (μHatZeta n ω - μ₀) = μ - μHatZeta n ω by ring,
            abs_div, abs_of_pos hσ₀, ← mul_div_assoc, le_div_iff₀ hσ₀, mul_comm]; exact hμ_ge
      · rintro ⟨ν, hν_min, hν_ge⟩
        refine ⟨μ₀ + σ₀ * ν, fun m _ ↦ ?_, ?_⟩
        · change ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - (μ₀ + σ₀ * ν)) / (σ₀ * ς)) ≤
            ∑ i ∈ ζ n, ρ ((μ₀ + σ₀ * ε n ω i - m) / (σ₀ * ς))
          rw [good_sum_affine_eq' _ _ _ _ hσ₀.ne', good_sum_affine_eq' _ _ _ _ hσ₀.ne',
            add_sub_cancel_left, mul_div_cancel_left₀ _ hσ₀.ne']
          exact hν_min (Set.mem_univ ((m - μ₀) / σ₀))
        · dsimp only [νHatZeta] at hν_ge
          have hdiff : μ₀ + σ₀ * ν - μHatZeta n ω = σ₀ * (ν - (μHatZeta n ω - μ₀) / σ₀) := by
            field_simp [hσ₀.ne']; ring
          rw [hdiff, abs_mul, abs_of_pos hσ₀, mul_left_comm]
          exact mul_le_mul_of_nonneg_left hν_ge hσ₀.le
  have hdist_norm : IsAssumpDistribution P ε (fun n ω ↦ σHat n ω / σ₀) ζ ρ 0 1 ς Vς :=
    isAssumpDistribution_iff.mpr ⟨hVς, by simpa only [div_one] using hσ_rate, hQ, hdiff2,
      ⟨νHatZeta, hνZ_meas, hνZ_min, hνZ_clt, hνZ_uniq⟩⟩
  have hpart1_norm := mEstimator_asymptotically_normal_normalized_part1 hρ hζ hlam hε_meas
    (fun n ↦ (hσ_meas n).div_const σ₀) hbdd_norm hcons_norm hdist_norm hνZ_meas hνZ_min hνZ_clt
  have hpart1 : ∀ δ > 0, ∀ γ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ S : Set (Ω n),
      MeasurableSet S ∧ 1 - γ < (P n).real S ∧ ∀ ω ∈ S, ∀ μ : ℝ,
        IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ μ →
          √(n : ℝ) * |μ - μHatZeta n ω| ≤ δ := by
    intro δ hδ γ hγ
    obtain ⟨n₀, hn₀⟩ := hpart1_norm (δ / σ₀) (div_pos hδ hσ₀) γ hγ
    refine ⟨n₀, fun n hn ↦ ?_⟩
    obtain ⟨S, hS_meas, hS_prob, hS_rate⟩ := hn₀ n hn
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
    have hle := hS_rate ω hω ((μ - μ₀) / σ₀) hν_min
    dsimp only [νHatZeta] at hle
    rw [← sub_div, show μ - μ₀ - (μHatZeta n ω - μ₀) = μ - μHatZeta n ω by ring, abs_div,
      abs_of_pos hσ₀, ← mul_div_assoc, div_le_div_iff_of_pos_right hσ₀] at hle
    exact hle
  refine ⟨⟨μHatZeta, hμZ_meas, hμZ_min, hμZ_clt, hpart1⟩, ?_⟩
  classical
  have hmin (n : ℕ) (hn : 1 ≤ n) : ∃ T : Ω n → ℝ, Measurable T ∧
      ∀ ω, IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (T ω) :=
    exists_measurable_isMinOn_sampleLoss hρ hn (Measurable.of_eval fun i ↦
      measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp (hε_meas n))))
      (hσ_meas n)
  let μHat : (n : ℕ) → Ω n → ℝ := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hmin n hn) else fun _ ↦ 0
  have hmeas : ∀ n, 1 ≤ n → Measurable (μHat n) := fun n hn ↦ by
    dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).1
  have hisMin : ∀ n, 1 ≤ n → ∀ ω,
      IsMinOn (sampleLoss ρ (fun i ↦ μ₀ + σ₀ * ε n ω i) (σHat n ω)) Set.univ (μHat n ω) :=
    fun n hn ω ↦ by
      dsimp only [μHat]; rw [dite_eq_left hn]; exact (Classical.choose_spec (hmin n hn)).2 ω
  have hmeas_all (n : ℕ) : Measurable (μHat n) := by
    by_cases hn : 1 ≤ n
    · exact hmeas n hn
    · dsimp only [μHat]; rw [dite_eq_right hn]; exact measurable_const
  refine ⟨μHat, hmeas, hisMin, tendstoInDistribution_of_tendstoInProb_sub hμZ_clt
    (fun n ↦ (((hmeas_all n).sub_const μ₀).const_mul _).aemeasurable)
    (tendstoInProb_iff_measureReal.mpr fun δ hδ ↦ Metric.tendsto_nhds.mpr fun γ hγ ↦ ?_)⟩
  obtain ⟨n₀, hn₀⟩ := hpart1 (δ / 2) (half_pos hδ) γ hγ
  refine eventually_atTop.mpr ⟨max 1 n₀, fun n hn ↦ ?_⟩
  obtain ⟨S, hS_meas, hS_prob, hS_rate⟩ := hn₀ n ((le_max_right 1 n₀).trans hn)
  have hsub : {ω | δ ≤ |√((ζ n).card : ℝ) * (μHat n ω - μ₀) -
      √((ζ n).card : ℝ) * (μHatZeta n ω - μ₀) - 0|} ⊆ Sᶜ := fun ω hω hmem ↦ by
    rw [Set.mem_ofPred_eq, sub_zero, ← mul_sub, show μHat n ω - μ₀ - (μHatZeta n ω - μ₀) =
      μHat n ω - μHatZeta n ω by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    have hcard_le : √((ζ n).card : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt
      (by exact_mod_cast (show (ζ n).card ≤ n by simpa using Finset.card_le_univ (ζ n)))
    have h1 := (mul_le_mul_of_nonneg_right hcard_le (abs_nonneg _)).trans
      (hS_rate ω hmem _ (hisMin n ((le_max_left 1 n₀).trans hn) ω))
    linarith
  have hlt := (measureReal_mono hsub).trans_lt (compl_lt_of_one_sub_lt' hS_meas hS_prob)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

end AsymptoticDistribution

end Papers.arxiv_2502_09145

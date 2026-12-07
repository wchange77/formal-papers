module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2609_20789.Annotations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Replication Loop Mechanisms, Termination, Integrability, and Unbiasedness

This module formalizes Section 4 of
Zachary Robertson, *Mutual Evaluation and Supervision without Peers* (`arXiv:2609.20789v1`):

* The canonical probability space `Papers.arxiv_2609_20789.replicationMeasure` on
  `ReplicationSample X R` induced by prior `P : PMF X` and channel `k : X → PMF R`.
* One-indexed hitting times `Papers.arxiv_2609_20789.altHittingTime` and
  `Papers.arxiv_2609_20789.nullHittingTime` (`\inf \varnothing = \infty`).
* Harmonic numbers `Papers.arxiv_2609_20789.harmonic`, Pearson collision payment
  `Papers.arxiv_2609_20789.pearsonPayment` ($W_{\chi^2}$), KL two-clock payment
  `Papers.arxiv_2609_20789.klPayment` ($W_{\mathrm{KL}}$), and scores
  `Papers.arxiv_2609_20789.pearsonScore`, `Papers.arxiv_2609_20789.klScore`
  (zero on invalid critics).
* Geometric harmonic and inverse-binomial identities
  (`Papers.arxiv_2609_20789.tsum_geom_harmonic`, `Papers.arxiv_2609_20789.tsum_geom_coe`).
* Theorem 4.1: almost-sure termination
  (`Papers.arxiv_2609_20789.altHittingTime_lt_top_ae`,
  `Papers.arxiv_2609_20789.nullHittingTime_lt_top_ae`), payment integrability
  (`Papers.arxiv_2609_20789.integrable_pearsonPayment`,
  `Papers.arxiv_2609_20789.integrable_klPayment`), Pearson collision-ratio identity
  (`Papers.arxiv_2609_20789.pearsonScore_annotationCritic_eq_collision_ratio`), and unbiasedness
  (`Papers.arxiv_2609_20789.pearsonScore_annotationCritic`,
  `Papers.arxiv_2609_20789.klScore_annotationCritic`).

## Source correspondence

* Section 4.1 (`sections/replication.tex` lines 9–62): `replicationMeasure`,
  `altHittingTime`, `nullHittingTime`.
* Section 4.2 (`sections/replication.tex` lines 64–81): `pearsonPayment`.
* Section 4.3 (`sections/replication.tex` lines 83–99): `harmonic`, `klPayment`.
* Section 4.4 (`sections/replication.tex` lines 101–192):
  `pearsonScore`, `klScore`, `altHittingTime_lt_top_ae`, `nullHittingTime_lt_top_ae`,
  `integrable_pearsonPayment`, `integrable_klPayment`,
  `pearsonScore_annotationCritic_eq_collision_ratio`, `pearsonScore_annotationCritic`,
  `klScore_annotationCritic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal
open MeasureTheory

section GeometricHarmonicIdentities

/-- Harmonic numbers $H_0 := 0$ and $H_m := \sum_{j=0}^{m-1} \frac{1}{j + 1}$. -/
noncomputable def harmonic (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1)

/-- Definitional unfolding of `harmonic`. -/
theorem harmonic_def (m : ℕ) :
    harmonic m = ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) :=
  rfl

/-- Base case $H_0 = 0$. -/
@[simp, grind =]
theorem harmonic_zero : harmonic 0 = 0 :=
  Finset.sum_range_zero _

/-- Recurrence $H_{m+1} = H_m + \frac{1}{m + 1}$. -/
@[simp, grind =]
theorem harmonic_succ (m : ℕ) :
    harmonic (m + 1) = harmonic m + (1 : ℝ) / (m + 1) := by
  rw [harmonic_def, Finset.sum_range_succ, ← harmonic_def]

/-- Nonnegativity of harmonic numbers: $0 \le H_m$. -/
theorem harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hne : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f := by
  have hnn : Summable (fun n : ℕ ↦ (ENNReal.ofReal (f n)).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hne
  refine (NNReal.summable_coe.mpr hnn).congr fun n ↦ ?_
  rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hf0 n)]

private lemma ennreal_tsum_eq_tsum_add_of_le_zero {f : ℕ → ℝ≥0∞} {k : ℕ}
    (h0 : ∀ i < k, f i = 0) :
    (∑' n : ℕ, f n) = ∑' m : ℕ, f (m + k) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    by_cases hNk : N ≤ k
    · rw [Finset.sum_eq_zero fun n hn ↦ h0 n (lt_of_lt_of_le (Finset.mem_range.mp hn) hNk)]
      exact bot_le
    · obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = k + M := ⟨N - k, by omega⟩
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun i hi ↦ h0 i (Finset.mem_range.mp hi)),
        zero_add]
      exact le_iSup_of_le M (Finset.sum_le_sum fun m _ ↦ by rw [Nat.add_comm k m])
  · refine iSup_le fun M ↦ le_iSup_of_le (k + M) ?_
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun i hi ↦ h0 i (Finset.mem_range.mp hi)),
      zero_add]
    exact Finset.sum_le_sum fun m _ ↦ by rw [Nat.add_comm m k]

private lemma ennreal_tsum_geom_succ_shift {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + j + 1)) =
      (ENNReal.ofReal (1 - p)) ^ (j + 1) := by
  have hterm : (fun m : ℕ ↦ ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + j + 1)) =
      fun m : ℕ ↦
        ((ENNReal.ofReal (1 - p)) ^ (j + 1) * ENNReal.ofReal p) * (ENNReal.ofReal (1 - p)) ^ m := by
    ext m
    rw [pow_add, pow_add, pow_one]
    ring
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hp1)]
    congr 1
    ring
  rw [hsub, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top, mul_one]

private lemma ennreal_tsum_geom_harmonic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n * harmonic n)) = ENNReal.ofReal (-Real.log p) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have habs : |1 - p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog : HasSum (fun j : ℕ ↦ (1 - p) ^ (j + 1) / ((j : ℝ) + 1)) (-Real.log p) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have hp_eq : 1 - (1 - p) = p := by ring
    rwa [hp_eq] at h
  have hsplit : (fun n : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ n * harmonic n)) =
      fun n : ℕ ↦ ∑' j : ℕ,
        if j < n then
          (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n) * ENNReal.ofReal (1 / ((j : ℝ) + 1))
        else 0 := by
    ext n
    rw [tsum_eq_sum (s := Finset.range n)
      (fun j hj ↦ ite_eq_right (Finset.mem_range.not.mp hj))]
    have hfin : (∑ j ∈ Finset.range n,
        if j < n then
          (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n) * ENNReal.ofReal (1 / ((j : ℝ) + 1))
        else 0) =
        (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n) * ENNReal.ofReal (harmonic n) := by
      rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)),
        ← Finset.mul_sum, harmonic_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    rw [hfin, ← ENNReal.ofReal_pow h1p_pos.le, ← ENNReal.ofReal_mul hp0.le,
      ← ENNReal.ofReal_mul (mul_nonneg hp0.le (pow_nonneg h1p_pos.le n))]
  rw [hsplit, tsum_comm]
  have hcol : (fun j : ℕ ↦ ∑' n : ℕ,
      if j < n then
        (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n) * ENNReal.ofReal (1 / ((j : ℝ) + 1))
      else 0) =
      fun j : ℕ ↦ ENNReal.ofReal ((1 - p) ^ (j + 1) / ((j : ℝ) + 1)) := by
    ext j
    rw [ennreal_tsum_eq_tsum_add_of_le_zero (k := j + 1) fun i hi ↦ ite_eq_right (by omega)]
    have hterm : (fun m : ℕ ↦
        if j < m + (j + 1) then
          (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + (j + 1))) *
            ENNReal.ofReal (1 / ((j : ℝ) + 1))
        else 0) =
        fun m : ℕ ↦
          (ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + j + 1)) *
            ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
      ext m
      rw [ite_eq_left (by omega), add_assoc]
    rw [hterm, ENNReal.tsum_mul_right, ennreal_tsum_geom_succ_shift hp0 hp1.le j,
      ← ENNReal.ofReal_pow h1p_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg h1p_pos.le (j + 1)), ← div_eq_mul_one_div]
  rw [hcol, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hlog.summable, hlog.tsum_eq]

/-- Summability of geometric harmonic weights for $0 < p \le 1$. -/
theorem summable_geom_harmonic {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun n : ℕ ↦ ‖p * (1 - p) ^ n * harmonic n‖) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases eq_or_lt_of_le hp1 with rfl | hplt
  · have hzero : (fun n : ℕ ↦ ‖(1 : ℝ) * (1 - 1) ^ n * harmonic n‖) = fun _ ↦ 0 := by
      ext n
      rcases n with _ | n <;> simp
    rw [hzero]
    exact summable_zero
  · have hpos : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n * harmonic n := fun n ↦
      mul_nonneg (mul_nonneg hp0.le (pow_nonneg h1p n)) (harmonic_nonneg n)
    have hsum : Summable (fun n : ℕ ↦ p * (1 - p) ^ n * harmonic n) :=
      summable_of_tsum_ofReal_ne_top hpos
        (by rw [ennreal_tsum_geom_harmonic hp0 hplt]; exact ENNReal.ofReal_ne_top)
    simpa [Real.norm_of_nonneg (hpos _)] using hsum

/-- Inverse-binomial harmonic expectation identity (`Section 4.4`): for $\tau \sim \mathrm{Geom}(p)$
with $0 < p \le 1$, $\sum_{n=0}^{\infty} p (1 - p)^n H_n = -\log p$. -/
theorem tsum_geom_harmonic {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, p * (1 - p) ^ n * harmonic n) = -Real.log p := by
  rcases eq_or_lt_of_le hp1 with rfl | hplt
  · have hzero : (fun n : ℕ ↦ (1 : ℝ) * (1 - 1) ^ n * harmonic n) = fun _ ↦ 0 := by
      ext n
      rcases n with _ | n <;> simp
    rw [hzero, tsum_zero, Real.log_one, neg_zero]
  · have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpos : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n * harmonic n := fun n ↦
      mul_nonneg (mul_nonneg hp0.le (pow_nonneg h1p n)) (harmonic_nonneg n)
    have hsum : Summable (fun n : ℕ ↦ p * (1 - p) ^ n * harmonic n) := by
      simpa [Real.norm_of_nonneg (hpos _)] using summable_geom_harmonic hp0 hp1
    have henn := ennreal_tsum_geom_harmonic hp0 hplt
    rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsum] at henn
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hpos)
      (neg_nonneg.mpr (Real.log_nonpos hp0.le hp1))).mp henn

private lemma ennreal_tsum_geom_coe {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n * (n : ℝ))) = ENNReal.ofReal ((1 - p) / p) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsplit : (fun n : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ n * (n : ℝ))) =
      fun n : ℕ ↦ ∑' j : ℕ,
        if j < n then ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n else 0 := by
    ext n
    rw [tsum_eq_sum (s := Finset.range n) (fun j hj ↦ ite_eq_right (Finset.mem_range.not.mp hj)),
      Finset.sum_congr rfl (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (n : ℝ≥0∞),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow h1p,
      ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (mul_nonneg hp0.le (pow_nonneg h1p n))]
  rw [hsplit, tsum_comm]
  have hcol : (fun j : ℕ ↦ ∑' n : ℕ,
      if j < n then ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ n else 0) =
      fun j : ℕ ↦ ENNReal.ofReal (1 - p) * (ENNReal.ofReal (1 - p)) ^ j := by
    ext j
    rw [ennreal_tsum_eq_tsum_add_of_le_zero (k := j + 1) fun i hi ↦ ite_eq_right (by omega)]
    have hterm : (fun m : ℕ ↦
        if j < m + (j + 1) then
          ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + (j + 1))
        else 0) =
        fun m : ℕ ↦ ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ (m + j + 1) := by
      ext m
      rw [ite_eq_left (by omega), add_assoc]
    rw [hterm, ennreal_tsum_geom_succ_shift hp0 hp1 j, pow_succ']
  rw [hcol, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1p]
    congr 1
    ring
  rw [hsub, ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul h1p, div_eq_mul_inv]

/-- Summability of shifted geometric mean weights for $0 < p \le 1$. -/
theorem summable_geom_coe {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun n : ℕ ↦ ‖p * (1 - p) ^ n * (n : ℝ)‖) := by
  have hpos : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n * (n : ℝ) := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦ p * (1 - p) ^ n * (n : ℝ)) :=
    summable_of_tsum_ofReal_ne_top hpos
      (by rw [ennreal_tsum_geom_coe hp0 hp1]; exact ENNReal.ofReal_ne_top)
  simpa [Real.norm_of_nonneg (hpos _)] using hsum

/-- Shifted geometric expectation identity (`Section 4.4`): for $\tau \sim \mathrm{Geom}(p)$
with $0 < p \le 1$, $\sum_{n=0}^{\infty} p (1 - p)^n n = \frac{1 - p}{p}$. -/
theorem tsum_geom_coe {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, p * (1 - p) ^ n * (n : ℝ)) = (1 - p) / p := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpos : ∀ n : ℕ, 0 ≤ p * (1 - p) ^ n * (n : ℝ) := fun n ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦ p * (1 - p) ^ n * (n : ℝ)) := by
    simpa [Real.norm_of_nonneg (hpos _)] using summable_geom_coe hp0 hp1
  have henn := ennreal_tsum_geom_coe hp0 hp1
  rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsum] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hpos) (div_nonneg h1p hp0.le)).mp henn

end GeometricHarmonicIdentities

section HittingTimeHelpers

private noncomputable def seqHitting0 {α : Type*} (S : Set α) (seq : ℕ → α) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, n = m ∧ seq m ∈ S}

private lemma seqHitting0_ne_top_iff {α : Type*} (S : Set α) (seq : ℕ → α) :
    seqHitting0 S seq ≠ ⊤ ↔ ∃ m : ℕ, seq m ∈ S := by
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    have hempty : {n : ℕ∞ | ∃ m : ℕ, n = m ∧ seq m ∈ S} = ∅ := by
      ext n
      simp [hnot]
    rw [seqHitting0, hempty, sInf_empty] at hne
    exact hne rfl
  · rintro ⟨m, hm⟩ htop
    have hle : seqHitting0 S seq ≤ m := sInf_le ⟨m, rfl, hm⟩
    rw [htop] at hle
    exact absurd (le_antisymm le_top hle) (ENat.natCast_ne_top m)

private lemma seqHitting0_eq_coe_iff {α : Type*} (S : Set α) (seq : ℕ → α) (m : ℕ) :
    seqHitting0 S seq = m ↔ (∀ i < m, seq i ∉ S) ∧ seq m ∈ S := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ k : ℕ, seq k ∈ S
    · have hm : m = Nat.find hex := by
        have hfind : seqHitting0 S seq = (Nat.find hex : ℕ∞) := by
          apply le_antisymm
          · exact sInf_le ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
          · refine le_sInf fun n hn ↦ ?_
            rcases hn with ⟨k, rfl, hk⟩
            exact Nat.cast_le.mpr (Nat.find_min' hex hk)
        rw [h] at hfind
        exact Nat.cast_injective hfind
      subst hm
      exact ⟨fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩
    · have hempty : {n : ℕ∞ | ∃ k : ℕ, n = k ∧ seq k ∈ S} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro k rfl hk
        exact hex ⟨k, hk⟩
      rw [seqHitting0, hempty, sInf_empty] at h
      exact absurd h.symm (ENat.natCast_ne_top m)
  · rintro ⟨hmin, hm⟩
    apply le_antisymm
    · exact sInf_le ⟨m, rfl, hm⟩
    · refine le_sInf fun n hn ↦ ?_
      rcases hn with ⟨k, rfl, hk⟩
      by_contra hlt
      rw [not_le, Nat.cast_lt] at hlt
      exact hmin k hlt hk

private def hitCylinder {α : Type*} (S : Set α) (n : ℕ) : Set (ℕ → α) :=
  Set.pi (Finset.range (n + 1)) (fun i ↦ if i = n then S else Sᶜ)

private lemma mem_hitCylinder_iff {α : Type*} (S : Set α) (n : ℕ) (seq : ℕ → α) :
    seq ∈ hitCylinder S n ↔ seqHitting0 S seq = n := by
  rw [seqHitting0_eq_coe_iff, hitCylinder, Set.mem_pi]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' := h i (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)))
      rw [ite_eq_right hi.ne] at hi'
      exact hi'
    · have hn' := h n (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self n)))
      rw [ite_eq_left rfl] at hn'
      exact hn'
  · rintro ⟨hmin, hn⟩ i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    split_ifs with hin
    · subst hin; exact hn
    · exact hmin i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin)

private lemma measurableSet_hitCylinder {α : Type*} [MeasurableSpace α]
    {S : Set α} (hS : MeasurableSet S) (n : ℕ) :
    MeasurableSet (hitCylinder S n) := by
  refine MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ?_
  split_ifs
  · exact hS
  · exact hS.compl

private lemma pairwise_disjoint_hitCylinder {α : Type*} (S : Set α) :
    Pairwise (fun m n ↦ Disjoint (hitCylinder S m) (hitCylinder S n)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro seq hm hn
  rw [mem_hitCylinder_iff] at hm hn
  exact hmn (Nat.cast_injective (hm.symm.trans hn))

private lemma measure_infinitePi_hitCylinder {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (hitCylinder S n) =
      ENNReal.ofReal ((μ S).toReal * (1 - (μ S).toReal) ^ n) := by
  have hle1 : (μ S).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h0 : 0 ≤ (μ S).toReal := ENNReal.toReal_nonneg
  have hself : μ S = ENNReal.ofReal (μ S).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top μ S)).symm
  have hcompl : μ Sᶜ = ENNReal.ofReal (1 - (μ S).toReal) := by
    rw [measure_compl hS (measure_ne_top μ S), measure_univ, ← ENNReal.ofReal_one]
    nth_rw 1 [hself]
    rw [← ENNReal.ofReal_sub _ h0]
  have hmeas : ∀ i : ℕ, MeasurableSet (if i = n then S else Sᶜ) := by
    intro i
    split_ifs
    · exact hS
    · exact hS.compl
  rw [hitCylinder, Measure.infinitePi_pi _ fun i _ ↦ hmeas i,
    Finset.prod_range_succ, ite_eq_left rfl, mul_comm _ (μ S)]
  have hprod : (∏ i ∈ Finset.range n, μ (if i = n then S else Sᶜ)) =
      (ENNReal.ofReal (1 - (μ S).toReal)) ^ n := by
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [ite_eq_right (Finset.mem_range.mp hi).ne]),
      Finset.prod_const, Finset.card_range, hcompl]
  rw [hprod, ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
  nth_rw 1 [hself]
  rw [← ENNReal.ofReal_mul h0]

private lemma ae_seqHitting0_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S)
    (hp : 0 < (μ S).toReal) :
    ∀ᵐ seq ∂(Measure.infinitePi fun _ : ℕ ↦ μ), seqHitting0 S seq < ⊤ := by
  let M : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hle1 : (μ S).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h1p : 0 ≤ 1 - (μ S).toReal := sub_nonneg.mpr hle1
  have hunion : M (⋃ n : ℕ, hitCylinder S n) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_hitCylinder S) (measurableSet_hitCylinder hS)]
    have hterm : (fun n : ℕ ↦ M (hitCylinder S n)) =
        fun n : ℕ ↦ ENNReal.ofReal (μ S).toReal * (ENNReal.ofReal (1 - (μ S).toReal)) ^ n := by
      ext n
      rw [measure_infinitePi_hitCylinder μ hS n, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1p]
    rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - (μ S).toReal) = ENNReal.ofReal (μ S).toReal := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1p]
      congr 1
      ring
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  have hcompl : M (⋃ n : ℕ, hitCylinder S n)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion (measurableSet_hitCylinder hS))
      (measure_ne_top M _), measure_univ, hunion]
    simp
  have hnot : M {seq | ¬ ∃ n : ℕ, seq ∈ hitCylinder S n} = 0 := by
    simpa [Set.compl_def, Set.mem_iUnion, not_exists] using hcompl
  filter_upwards [ae_iff.mpr hnot] with seq ⟨n, hn⟩
  rw [(mem_hitCylinder_iff S n seq).mp hn]
  exact ENat.natCast_lt_top n

private lemma integrable_and_integral_seqHitting0 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S)
    (hp : 0 < (μ S).toReal) (pay : ℕ → ℝ)
    (hsum : Summable (fun n : ℕ ↦ ‖pay n‖ * ((μ S).toReal * (1 - (μ S).toReal) ^ n))) :
    Integrable
        (fun seq : ℕ → α ↦
          if seqHitting0 S seq ≠ ⊤ then pay (seqHitting0 S seq).toNat else 0)
        (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
      (∫ seq : ℕ → α,
          if seqHitting0 S seq ≠ ⊤ then pay (seqHitting0 S seq).toNat else 0
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
        ∑' n : ℕ, ((μ S).toReal * (1 - (μ S).toReal) ^ n) * pay n := by
  classical
  let M : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  let F : (ℕ → α) → ℝ := fun seq ↦
    if seqHitting0 S seq ≠ ⊤ then pay (seqHitting0 S seq).toNat else 0
  have hae : ∀ᵐ seq ∂M, seq ∈ ⋃ n : ℕ, hitCylinder S n := by
    filter_upwards [ae_seqHitting0_lt_top μ hS hp] with seq hseq
    have hex : ∃ m : ℕ, seq m ∈ S := (seqHitting0_ne_top_iff S seq).mp hseq.ne
    exact Set.mem_iUnion.mpr ⟨Nat.find hex, (mem_hitCylinder_iff S _ seq).mpr
      ((seqHitting0_eq_coe_iff S seq _).mpr ⟨fun i hi ↦ Nat.find_min hex hi,
        Nat.find_spec hex⟩)⟩
  have hM : M = Measure.sum (fun n : ℕ ↦ M.restrict (hitCylinder S n)) := by
    rw [← Measure.restrict_iUnion (pairwise_disjoint_hitCylinder S) (measurableSet_hitCylinder hS),
      Measure.restrict_eq_self_of_ae_mem hae]
  have hpiece : ∀ n : ℕ,
      Integrable F (M.restrict (hitCylinder S n)) ∧
        (∫ seq, F seq ∂M.restrict (hitCylinder S n)) =
          ((μ S).toReal * (1 - (μ S).toReal) ^ n) * pay n ∧
        (∫ seq, ‖F seq‖ ∂M.restrict (hitCylinder S n)) =
          ‖pay n‖ * ((μ S).toReal * (1 - (μ S).toReal) ^ n) := by
    intro n
    have heq : Set.EqOn F (fun _ ↦ pay n) (hitCylinder S n) := by
      intro seq hseq
      have hn := (mem_hitCylinder_iff S n seq).mp hseq
      simp [F, hn]
    have hconst : Integrable (fun _ : ℕ → α ↦ pay n) (M.restrict (hitCylinder S n)) :=
      integrableOn_const (hs := measure_ne_top M _)
    have hint : Integrable F (M.restrict (hitCylinder S n)) :=
      (integrableOn_congr_fun heq (measurableSet_hitCylinder hS n)).mpr hconst
    have hle1 : (μ S).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hint_val : (∫ seq, F seq ∂M.restrict (hitCylinder S n)) =
        ((μ S).toReal * (1 - (μ S).toReal) ^ n) * pay n := by
      rw [setIntegral_congr_fun (measurableSet_hitCylinder hS n) heq, setIntegral_const,
        Measure.real, measure_infinitePi_hitCylinder μ hS n,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg
          (pow_nonneg (sub_nonneg.mpr hle1) n)),
        smul_eq_mul]
    have heq_norm : Set.EqOn (fun seq ↦ ‖F seq‖) (fun _ ↦ ‖pay n‖) (hitCylinder S n) :=
      fun seq hseq ↦ congrArg norm (heq hseq)
    have hint_norm : (∫ seq, ‖F seq‖ ∂M.restrict (hitCylinder S n)) =
        ‖pay n‖ * ((μ S).toReal * (1 - (μ S).toReal) ^ n) := by
      rw [setIntegral_congr_fun (measurableSet_hitCylinder hS n) heq_norm, setIntegral_const,
        Measure.real, measure_infinitePi_hitCylinder μ hS n,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg
          (pow_nonneg (sub_nonneg.mpr hle1) n)),
        smul_eq_mul, mul_comm]
    exact ⟨hint, hint_val, hint_norm⟩
  have hint_M : Integrable F M := by
    rw [hM]
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ seq, ‖F seq‖ ∂M.restrict (hitCylinder S n)) := by
      simp_rw [fun n ↦ (hpiece n).2.2]
      exact hsum
    exact integrable_sum_measure (fun n ↦ (hpiece n).1) hnorm_sum
  refine ⟨hint_M, ?_⟩
  change (∫ seq, F seq ∂M) = _
  rw [hM, integral_sum_measure (by rw [← hM]; exact hint_M)]
  refine tsum_congr fun n ↦ (hpiece n).2.1

end HittingTimeHelpers

section ReplicationMechanism

variable {X R : Type*}

/-- Equivalence decomposing `ReplicationSample X R` into task, anchor, alternative sequence, and
null task-return pair sequence. -/
def sampleEquiv (X R : Type*) :
    ReplicationSample X R ≃ X × R × (ℕ → R) × (ℕ → X × R) where
  toFun ω := (ω.task, ω.anchor, ω.altSeq, fun n ↦ (ω.nullTasks n, ω.nullSeq n))
  invFun s := ⟨s.1, s.2.1, s.2.2.1, fun n ↦ (s.2.2.2 n).1, fun n ↦ (s.2.2.2 n).2⟩
  left_inv ω := by ext <;> rfl
  right_inv s := by rcases s with ⟨x, y, alt, null⟩; rfl

/-- Canonical discrete cylinder $\sigma$-algebra on `ReplicationSample X R`. -/
@[instance_reducible]
def replicationMeasurableSpace (X R : Type*) : MeasurableSpace (ReplicationSample X R) :=
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  MeasurableSpace.comap (sampleEquiv X R) inferInstance

/-- Canonical measurable space instance on `ReplicationSample X R`. -/
instance (X R : Type*) : MeasurableSpace (ReplicationSample X R) :=
  replicationMeasurableSpace X R

private lemma measurable_sampleEquiv :
    let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
    Measurable (sampleEquiv X R) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
  exact measurable_iff_comap_le.mpr le_rfl

private lemma measurable_anchor :
    let _ : MeasurableSpace R := ⊤
    Measurable (fun ω : ReplicationSample X R ↦ ω.anchor) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
  exact (measurable_fst.comp measurable_snd).comp measurable_sampleEquiv

private lemma measurable_altSeq (n : ℕ) :
    let _ : MeasurableSpace R := ⊤
    Measurable (fun ω : ReplicationSample X R ↦ ω.altSeq n) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
  exact ((measurable_pi_apply n).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))).comp measurable_sampleEquiv

private lemma measurable_nullSeq (n : ℕ) :
    let _ : MeasurableSpace R := ⊤
    Measurable (fun ω : ReplicationSample X R ↦ ω.nullSeq n) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
  have h1 : Measurable (fun f : ℕ → X × R ↦ (f n).2) := measurable_snd.comp (measurable_pi_apply n)
  exact (h1.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    measurable_sampleEquiv

/-- Embedding a fiber trajectory `(alt, null)` with fixed task `x` and anchor `y` into
`ReplicationSample X R`. -/
def fiberSampleEmbed (X R : Type*) (x : X) (y : R) :
    (ℕ → R) × (ℕ → X × R) → ReplicationSample X R :=
  fun q ↦ ⟨x, y, q.1, fun n ↦ (q.2 n).1, fun n ↦ (q.2 n).2⟩

private lemma measurable_fiberSampleEmbed (X R : Type*) (x : X) (y : R) :
    let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
    Measurable (fiberSampleEmbed X R x y) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace R := ⊤
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap (fiberSampleEmbed X R x y)
      (MeasurableSpace.comap (sampleEquiv X R)
        (inferInstance : MeasurableSpace (X × R × (ℕ → R) × (ℕ → X × R)))) ≤
    Prod.instMeasurableSpace
  rw [MeasurableSpace.comap_comp]
  exact (measurable_const.prodMk
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).comap_le

/-- Canonical probability measure on `ReplicationSample X R` induced by task prior `P : PMF X`
and worker reporting channel `k : X → PMF R`:
* `task` $x \sim P$,
* `anchor` $Y \sim k(x)$ and `altSeq` $(\widetilde{Y}_n)_{n \ge 1}$ i.i.d. $\sim k(x)$,
* `(nullTasks, nullSeq)` $((x_n, Z_n))_{n \ge 1}$ i.i.d. $\sim P \otimes k$. -/
noncomputable def replicationMeasure (P : PMF X) (k : X → PMF R) :
    Measure (ReplicationSample X R) :=
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  Measure.sum fun xy : X × R ↦
    (P xy.1 * k xy.1 xy.2) •
      Measure.map (fiberSampleEmbed X R xy.1 xy.2)
        ((Measure.infinitePi fun _ : ℕ ↦ (k xy.1).toMeasure).prod
          (Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure))

/-- `replicationMeasure P k` is a probability measure on `ReplicationSample X R`. -/
instance isProbabilityMeasure_replicationMeasure (P : PMF X) (k : X → PMF R) :
    IsProbabilityMeasure (replicationMeasure P k) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  constructor
  rw [replicationMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul]
  have hfiber_univ : ∀ xy : X × R,
      Measure.map (fiberSampleEmbed X R xy.1 xy.2)
        ((Measure.infinitePi fun _ : ℕ ↦ (k xy.1).toMeasure).prod
          (Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure)) Set.univ = 1 := by
    intro xy
    rw [Measure.map_apply (measurable_fiberSampleEmbed X R xy.1 xy.2) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  simp_rw [hfiber_univ, mul_one]
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, PMF.tsum_coe]

private noncomputable def seqHitting1 (p : ℕ → Bool) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ p n = true}

/-- One-indexed alternative hitting time (`Section 4.1`):
$\tau_{\mathrm{alternative}} := \inf\{n \ge 1 : c(Y, \widetilde{Y}_n) = 1\}$,
with $\inf \varnothing = \infty$. -/
noncomputable def altHittingTime (c : R × R → Bool) (ω : ReplicationSample X R) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ c (ω.anchor, ω.altSeq n) = true}

/-- One-indexed null hitting time (`Section 4.1`):
$\tau_{\mathrm{null}} := \inf\{n \ge 1 : c(Y, Z_n) = 1\}$, with $\inf \varnothing = \infty$. -/
noncomputable def nullHittingTime (c : R × R → Bool) (ω : ReplicationSample X R) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ c (ω.anchor, ω.nullSeq n) = true}

private lemma seqHitting1_eq_top_of_forall (p : ℕ → Bool) (hnot : ∀ n : ℕ, p n ≠ true) :
    seqHitting1 p = ⊤ := by
  have hempty : {m : ℕ∞ | ∃ n : ℕ, m = (n + 1 : ℕ) ∧ p n = true} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun n _ ↦ hnot n
  rw [seqHitting1, hempty, sInf_empty]

private lemma hittingTime_eq_top_iff (p : ℕ → Bool) :
    seqHitting1 p = ⊤ ↔ ∀ n : ℕ, p n ≠ true := by
  refine ⟨fun h n hn ↦ ?_, seqHitting1_eq_top_of_forall p⟩
  have hle : seqHitting1 p ≤ (n + 1 : ℕ) := sInf_le ⟨n, rfl, hn⟩
  rw [h] at hle
  exact absurd (le_antisymm le_top hle) (ENat.natCast_ne_top (n + 1))

private lemma hittingTime_eq_zero_iff (p : ℕ → Bool) :
    seqHitting1 p = 0 ↔ False := by
  classical
  simp only [iff_false]
  intro h
  by_cases hex : ∃ i : ℕ, p i = true
  · have h1 : (1 : ℕ∞) ≤ seqHitting1 p :=
      le_sInf fun x ⟨j, hj, _⟩ ↦ hj ▸ Nat.cast_le.mpr (Nat.succ_pos j)
    rw [h] at h1
    exact absurd h1 (by simp)
  · push Not at hex
    rw [seqHitting1_eq_top_of_forall p hex] at h
    exact absurd h.symm (ENat.natCast_ne_top 0)

private lemma hittingTime_eq_succ_iff (p : ℕ → Bool) (n : ℕ) :
    seqHitting1 p = (n + 1 : ℕ) ↔ (∀ i < n, p i ≠ true) ∧ p n = true := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ i : ℕ, p i = true
    · have hfind : seqHitting1 p = ((Nat.find hex + 1 : ℕ) : ℕ∞) := by
        apply le_antisymm
        · exact sInf_le ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
        · refine le_sInf fun x ⟨j, hj, hj_spec⟩ ↦ ?_
          exact hj ▸ Nat.cast_le.mpr (Nat.succ_le_succ (Nat.find_min' hex hj_spec))
      rw [h] at hfind
      obtain rfl : n = Nat.find hex := Nat.succ.inj (Nat.cast_injective hfind)
      exact ⟨fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩
    · push Not at hex
      rw [seqHitting1_eq_top_of_forall p hex] at h
      exact absurd h.symm (ENat.natCast_ne_top (n + 1))
  · rintro ⟨hmin, hn⟩
    apply le_antisymm
    · exact sInf_le ⟨n, rfl, hn⟩
    · refine le_sInf fun x ⟨j, hj, hj_spec⟩ ↦ ?_
      rw [hj]
      by_contra hlt
      rw [not_le] at hlt
      exact hmin j (Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp hlt)) hj_spec

private lemma measurable_hittingTime {f : ReplicationSample X R → ℕ → Bool}
    (hf : ∀ n : ℕ, Measurable (fun ω ↦ f ω n)) :
    Measurable (fun ω ↦ seqHitting1 (f ω)) := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  refine measurable_to_countable' fun k ↦ ?_
  have hstep : ∀ n : ℕ, MeasurableSet {ω : ReplicationSample X R | f ω n = true} :=
    fun n ↦ (hf n) (measurableSet_singleton true)
  cases k using ENat.recTopCoe with
  | top =>
    have hset : (fun ω ↦ seqHitting1 (f ω)) ⁻¹' {⊤} = ⋂ n : ℕ, {ω | f ω n ≠ true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hittingTime_eq_top_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact MeasurableSet.iInter fun n ↦ (hstep n).compl
  | coe m =>
    rcases m with _ | n
    · have hset : (fun ω ↦ seqHitting1 (f ω)) ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext ω
        simp only [Nat.cast_zero, Set.mem_preimage, Set.mem_singleton_iff,
          hittingTime_eq_zero_iff, Set.mem_empty_iff_false]
      rw [hset]
      exact MeasurableSet.empty
    · have hset : (fun ω ↦ seqHitting1 (f ω)) ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
          (⋂ i < n, {ω | f ω i ≠ true}) ∩ {ω | f ω n = true} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hittingTime_eq_succ_iff,
          Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_ofPred_eq]
      rw [hset]
      exact (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ (hstep i).compl).inter (hstep n)

private lemma measurable_altHittingTime [Countable R] (c : R × R → Bool) :
    Measurable (altHittingTime (X := X) c) := by
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  exact measurable_hittingTime fun n ↦
    (measurable_of_countable c).comp (measurable_anchor.prodMk (measurable_altSeq n))

private lemma measurable_nullHittingTime [Countable R] (c : R × R → Bool) :
    Measurable (nullHittingTime (X := X) c) := by
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  exact measurable_hittingTime fun n ↦
    (measurable_of_countable c).comp (measurable_anchor.prodMk (measurable_nullSeq n))

/-- Pearson collision payment (`Section 4.2`):
$W_{\chi^2} := -1$ when $c(Y, \widetilde{Y}_1) = 0$, and $W_{\chi^2} := \tau_{\mathrm{null}} - 1$
when $c(Y, \widetilde{Y}_1) = 1$. -/
noncomputable def pearsonPayment (c : R × R → Bool) (ω : ReplicationSample X R) : ℝ :=
  if c (ω.anchor, ω.altSeq 0) = true then
    if nullHittingTime c ω ≠ ⊤ then ((nullHittingTime c ω).toNat - 1 : ℝ) else 0
  else -1

/-- Definitional unfolding of `pearsonPayment`. -/
theorem pearsonPayment_def (c : R × R → Bool) (ω : ReplicationSample X R) :
    pearsonPayment c ω =
      if c (ω.anchor, ω.altSeq 0) = true then
        if nullHittingTime c ω ≠ ⊤ then ((nullHittingTime c ω).toNat - 1 : ℝ) else 0
      else -1 :=
  rfl

/-- KL two-clock payment (`Section 4.3`):
$W_{\mathrm{KL}} := H_{\tau_{\mathrm{null}} - 1} - H_{\tau_{\mathrm{alternative}} - 1}$. -/
noncomputable def klPayment (c : R × R → Bool) (ω : ReplicationSample X R) : ℝ :=
  if altHittingTime c ω ≠ ⊤ ∧ nullHittingTime c ω ≠ ⊤ then
    harmonic ((nullHittingTime c ω).toNat - 1) - harmonic ((altHittingTime c ω).toNat - 1)
  else 0

/-- Definitional unfolding of `klPayment`. -/
theorem klPayment_def (c : R × R → Bool) (ω : ReplicationSample X R) :
    klPayment c ω =
      if altHittingTime c ω ≠ ⊤ ∧ nullHittingTime c ω ≠ ⊤ then
        harmonic ((nullHittingTime c ω).toNat - 1) - harmonic ((altHittingTime c ω).toNat - 1)
      else 0 :=
  rfl

private lemma measurable_pearsonPayment [Countable R] (c : R × R → Bool) :
    Measurable (pearsonPayment (X := X) c) := by
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  have hgate : MeasurableSet {ω : ReplicationSample X R | c (ω.anchor, ω.altSeq 0) = true} :=
    ((measurable_of_countable c).comp (measurable_anchor.prodMk (measurable_altSeq 0)))
      (measurableSet_singleton true)
  have htail : Measurable (fun ω : ReplicationSample X R ↦
      if nullHittingTime c ω ≠ ⊤ then ((nullHittingTime c ω).toNat - 1 : ℝ) else 0) :=
    (measurable_of_countable (fun k : ℕ∞ ↦ if k ≠ ⊤ then (k.toNat - 1 : ℝ) else 0)).comp
      (measurable_nullHittingTime c)
  exact Measurable.ite hgate htail measurable_const

private lemma measurable_klPayment [Countable R] (c : R × R → Bool) :
    Measurable (klPayment (X := X) c) :=
  (measurable_of_countable (fun p : ℕ∞ × ℕ∞ ↦
      if p.1 ≠ ⊤ ∧ p.2 ≠ ⊤ then
        harmonic (p.2.toNat - 1) - harmonic (p.1.toNat - 1)
      else 0)).comp
    ((measurable_altHittingTime c).prodMk (measurable_nullHittingTime c))

/-- Expected Pearson evaluation score (`Section 4.4`):
$u_{\chi^2}(c; P, k) := \mathbb{E}[W_{\chi^2}]$ when $c$ is valid, and $0$ otherwise. -/
noncomputable def pearsonScore (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) : ℝ :=
  @ite ℝ (IsEquivCritic c) (Classical.propDecidable _)
    (∫ ω, pearsonPayment c ω ∂(replicationMeasure P k)) 0

/-- Definitional unfolding of `pearsonScore`. -/
theorem pearsonScore_def (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) :
    pearsonScore c P k =
      @ite ℝ (IsEquivCritic c) (Classical.propDecidable _)
        (∫ ω, pearsonPayment c ω ∂(replicationMeasure P k)) 0 :=
  rfl

/-- Expected KL evaluation score (`Section 4.4`):
$u_{\mathrm{KL}}(c; P, k) := \mathbb{E}[W_{\mathrm{KL}}]$ when $c$ is valid, and $0$ otherwise. -/
noncomputable def klScore (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) : ℝ :=
  @ite ℝ (IsEquivCritic c) (Classical.propDecidable _)
    (∫ ω, klPayment c ω ∂(replicationMeasure P k)) 0

/-- Definitional unfolding of `klScore`. -/
theorem klScore_def (c : R × R → Bool)
    (P : PMF X) (k : X → PMF R) :
    klScore c P k =
      @ite ℝ (IsEquivCritic c) (Classical.propDecidable _)
        (∫ ω, klPayment c ω ∂(replicationMeasure P k)) 0 :=
  rfl

/-- Invalid critics receive zero Pearson score (`Section 4.1`). -/
@[simp, grind =]
theorem pearsonScore_of_not_isEquivCritic {c : R × R → Bool}
    (hc : ¬ IsEquivCritic c) (P : PMF X) (k : X → PMF R) :
    pearsonScore c P k = 0 := by
  rw [pearsonScore_def]
  split_ifs
  rfl

/-- Invalid critics receive zero KL score (`Section 4.1`). -/
@[simp, grind =]
theorem klScore_of_not_isEquivCritic {c : R × R → Bool}
    (hc : ¬ IsEquivCritic c) (P : PMF X) (k : X → PMF R) :
    klScore c P k = 0 := by
  rw [klScore_def]
  split_ifs
  rfl

/-- Valid critics evaluate Pearson score via expectation (`Section 4.4`). -/
@[simp, grind =]
theorem pearsonScore_of_isEquivCritic {c : R × R → Bool}
    (hc : IsEquivCritic c) (P : PMF X) (k : X → PMF R) :
    pearsonScore c P k = ∫ ω, pearsonPayment c ω ∂(replicationMeasure P k) := by
  rw [pearsonScore_def]
  split_ifs
  rfl

/-- Valid critics evaluate KL score via expectation (`Section 4.4`). -/
@[simp, grind =]
theorem klScore_of_isEquivCritic {c : R × R → Bool}
    (hc : IsEquivCritic c) (P : PMF X) (k : X → PMF R) :
    klScore c P k = ∫ ω, klPayment c ω ∂(replicationMeasure P k) := by
  rw [klScore_def]
  split_ifs
  rfl

private lemma hittingTime_fiber_eq {α : Type*} (p : α → Bool) (S : Set α)
    (hp : ∀ a, p a = true ↔ a ∈ S) (seq : ℕ → α) :
    sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ p (seq n) = true} =
      seqHitting0 S seq + 1 := by
  classical
  by_cases hex : ∃ m : ℕ, seq m ∈ S
  · have hm : seqHitting0 S seq = Nat.find hex :=
      (seqHitting0_eq_coe_iff S seq _).mpr ⟨fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩
    have halt : sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ p (seq n) = true} =
        ((Nat.find hex + 1 : ℕ) : ℕ∞) := by
      apply le_antisymm
      · exact sInf_le ⟨Nat.find hex, rfl, (hp (seq (Nat.find hex))).mpr (Nat.find_spec hex)⟩
      · refine le_sInf fun k ⟨n, hk, hn⟩ ↦ ?_
        exact hk ▸ Nat.cast_le.mpr (Nat.succ_le_succ (Nat.find_min' hex ((hp (seq n)).mp hn)))
    rw [hm, halt, Nat.cast_add, Nat.cast_one]
  · have htop1 : seqHitting0 S seq = ⊤ := by
      by_contra hne
      exact hex ((seqHitting0_ne_top_iff S seq).mp hne)
    have htop2 : seqHitting1 (fun n ↦ p (seq n)) = ⊤ :=
      seqHitting1_eq_top_of_forall (fun n ↦ p (seq n)) fun n hn ↦ hex ⟨n, (hp (seq n)).mp hn⟩
    rw [htop1, ← seqHitting1, htop2, top_add]

private lemma altHittingTime_fiber_eq {B : Type*} [DecidableEq B] (g : R → B)
    (x : X) (y : R) (alt : ℕ → R) (null : ℕ → X × R) :
    altHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) =
      seqHitting0 {y' : R | g y' = g y} alt + 1 := by
  simp only [altHittingTime, fiberSampleEmbed, annotationCritic_apply]
  exact hittingTime_fiber_eq (fun y' ↦ decide (g y = g y')) {y' : R | g y' = g y}
    (fun y' ↦ decide_eq_true_iff.trans eq_comm) alt

private lemma nullHittingTime_fiber_eq {B : Type*} [DecidableEq B] (g : R → B)
    (x : X) (y : R) (alt : ℕ → R) (null : ℕ → X × R) :
    nullHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) =
      seqHitting0 {z : X × R | g z.2 = g y} null + 1 := by
  simp only [nullHittingTime, fiberSampleEmbed, annotationCritic_apply]
  exact hittingTime_fiber_eq (fun z : X × R ↦ decide (g y = g z.2)) {z : X × R | g z.2 = g y}
    (fun z ↦ decide_eq_true_iff.trans eq_comm) null

end ReplicationMechanism

section ReplicationTheorem

variable {X R B : Type*}

private lemma fiber_match_pos_of_ne_zero
    (P : PMF X) (k : X → PMF R) (g : R → B) {x : X} {y : R}
    (hx : P x ≠ 0) (hy : k x y ≠ 0) :
    0 < (((k x).map g) (g y)).toReal ∧
      0 < (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal := by
  classical
  let kA : X → PMF B := fun x' ↦ (k x').map g
  have hqx_le : k x y ≤ kA x (g y) := by
    rw [PMF.map_apply]
    exact le_trans (le_of_eq (ite_eq_left rfl).symm)
      (le_tsum (fun y' ↦ if g y = g y' then k x y' else 0) y)
  have hqx_pos : 0 < (kA x (g y)).toReal :=
    ENNReal.toReal_pos ((pos_iff_ne_zero.mpr hy).trans_le hqx_le).ne' ((kA x).apply_ne_top _)
  have hpa_le : P x * kA x (g y) ≤ (jointTaskReturn P kA).map Prod.snd (g y) := by
    rw [PMF.map_apply (f := Prod.snd)]
    refine le_trans ?_
      (le_tsum (fun p : X × B ↦ if g y = Prod.snd p then jointTaskReturn P kA p else 0) (x, g y))
    simp
  have hpa_pos : 0 < ((jointTaskReturn P kA).map Prod.snd (g y)).toReal :=
    ENNReal.toReal_pos
      ((ENNReal.mul_pos hx ((pos_iff_ne_zero.mpr hy).trans_le hqx_le).ne').trans_le hpa_le).ne'
      (((jointTaskReturn P kA).map Prod.snd).apply_ne_top _)
  exact ⟨hqx_pos, hpa_pos⟩

private lemma alt_measure_eq [Finite R]
    (k : X → PMF R) (g : R → B) (x : X) (y : R) :
    let _ : MeasurableSpace R := ⊤
    ((k x).toMeasure {y' : R | g y' = g y}).toReal = (((k x).map g) (g y)).toReal := by
  classical
  let _ : MeasurableSpace R := ⊤
  let _ := Fintype.ofFinite R
  congr 1
  rw [PMF.toMeasure_apply_fintype, PMF.map_apply,
    tsum_fintype (L := SummationFilter.unconditional _)]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  by_cases h : g y' = g y <;> simp [Set.indicator, h, Ne.symm]

private lemma null_measure_eq [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) (g : R → B) (y : R) :
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace R := ⊤
    ((jointTaskReturn P k).toMeasure {z : X × R | g z.2 = g y}).toReal =
      (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ := Fintype.ofFinite (X × R)
  congr 1
  rw [PMF.toMeasure_apply_fintype, ← tsum_fintype (L := SummationFilter.unconditional _),
    PMF.map_apply, tsum_prod', tsum_prod']
  refine tsum_congr fun x ↦ ?_
  have hrhs : (∑' a : B,
      if g y = Prod.snd (x, a) then
        jointTaskReturn P (fun x' ↦ (k x').map g) (x, a)
      else 0) =
      P x * ∑' r : R, if g r = g y then k x r else 0 := by
    rw [tsum_eq_single (g y)]
    · simp only [ite_true, jointTaskReturn_apply, PMF.map_apply]
      congr 1
      refine tsum_congr fun r ↦ ?_
      by_cases h : g r = g y <;> simp [h, Ne.symm]
    · intro b hb
      simp [Ne.symm hb]
  rw [hrhs, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  by_cases h : g r = g y <;> simp [Set.indicator, jointTaskReturn_apply, h]

private lemma seqHitting0_eq_toNat_of_lt_top {α : Type*} {S : Set α} {seq : ℕ → α}
    (hlt : seqHitting0 S seq < ⊤) :
    seqHitting0 S seq = (seqHitting0 S seq).toNat := by
  classical
  have hex : ∃ m : ℕ, seq m ∈ S := (seqHitting0_ne_top_iff S seq).mp hlt.ne
  have hcoe : seqHitting0 S seq = Nat.find hex :=
    (seqHitting0_eq_coe_iff S seq _).mpr ⟨fun i hi ↦ Nat.find_min hex hi, Nat.find_spec hex⟩
  rw [hcoe, ENat.toNat_natCast]

private lemma replication_ae_iff [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) (Q : ReplicationSample X R → Prop)
    (hQ : MeasurableSet {ω : ReplicationSample X R | Q ω}) :
    (∀ᵐ ω ∂(replicationMeasure P k), Q ω) ↔
      ∀ (x : X) (y : R), P x ≠ 0 → k x y ≠ 0 →
        let _ : MeasurableSpace X := ⊤
        let _ : MeasurableSpace R := ⊤
        ∀ᵐ q ∂((Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure).prod
            (Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure)),
          Q (fiberSampleEmbed X R x y q) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  rw [replicationMeasure, Measure.ae_sum_iff, Prod.forall]
  dsimp only
  refine forall₂_congr fun x y ↦ ?_
  by_cases hzero : P x * k x y = 0
  · rcases mul_eq_zero.mp hzero with h | h <;> simp [h]
  · obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hzero
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hzero, ← ae_iff,
      ae_map_iff (measurable_fiberSampleEmbed X R x y).aemeasurable hQ]
    exact ⟨fun h _ _ ↦ h, fun h ↦ h hx hy⟩

/-- Almost-sure termination of the alternative replication loop (`\label{thm:replication}`,
`Replication.termination`). -/
theorem altHittingTime_lt_top_ae [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) {c : R × R → Bool} (hc : IsEquivCritic c) :
    ∀ᵐ ω ∂(replicationMeasure P k), altHittingTime c ω < ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
  have hQ :
      MeasurableSet {ω : ReplicationSample X R | altHittingTime (annotationCritic g) ω < ⊤} := by
    convert (measurable_altHittingTime (annotationCritic g)) (measurableSet_singleton ⊤).compl
    simp [lt_top_iff_ne_top]
  rw [replication_ae_iff P k _ hQ]
  intro x y hx hy
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let S : Set R := {y' : R | g y' = g y}
  have hpos : 0 < ((k x).toMeasure S).toReal :=
    (alt_measure_eq k g x y).symm ▸ (fiber_match_pos_of_ne_zero P k g hx hy).1
  have hae : ∀ᵐ alt ∂(Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure), seqHitting0 S alt < ⊤ :=
    ae_seqHitting0_lt_top (k x).toMeasure MeasurableSet.of_discrete hpos
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with ⟨alt, null⟩ hlt
  rw [altHittingTime_fiber_eq g x y alt null]
  exact ENat.add_lt_top.mpr ⟨hlt, ENat.natCast_lt_top 1⟩

/-- Almost-sure termination of the null replication loop (`\label{thm:replication}`,
`Replication.termination`). -/
theorem nullHittingTime_lt_top_ae [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) {c : R × R → Bool} (hc : IsEquivCritic c) :
    ∀ᵐ ω ∂(replicationMeasure P k), nullHittingTime c ω < ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
  have hQ :
      MeasurableSet {ω : ReplicationSample X R | nullHittingTime (annotationCritic g) ω < ⊤} := by
    convert (measurable_nullHittingTime (annotationCritic g)) (measurableSet_singleton ⊤).compl
    simp [lt_top_iff_ne_top]
  rw [replication_ae_iff P k _ hQ]
  intro x y hx hy
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let S : Set (X × R) := {z : X × R | g z.2 = g y}
  have hpos : 0 < ((jointTaskReturn P k).toMeasure S).toReal :=
    (null_measure_eq P k g y).symm ▸ (fiber_match_pos_of_ne_zero P k g hx hy).2
  have hae : ∀ᵐ null ∂(Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure),
      seqHitting0 S null < ⊤ :=
    ae_seqHitting0_lt_top (jointTaskReturn P k).toMeasure MeasurableSet.of_discrete hpos
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with ⟨alt, null⟩ hlt
  rw [nullHittingTime_fiber_eq g x y alt null]
  exact ENat.add_lt_top.mpr ⟨hlt, ENat.natCast_lt_top 1⟩

private lemma hitting0_harmonic_integrable_and_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S)
    {p : ℝ} (hmeas : (μ S).toReal = p) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Integrable
        (fun seq : ℕ → α ↦
          if seqHitting0 S seq ≠ ⊤ then harmonic (seqHitting0 S seq).toNat else 0)
        (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
      (∫ seq : ℕ → α,
          if seqHitting0 S seq ≠ ⊤ then harmonic (seqHitting0 S seq).toNat else 0
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = -Real.log p := by
  have h := integrable_and_integral_seqHitting0 μ hS (hmeas ▸ hp0) harmonic (by
    rw [hmeas]
    refine (summable_geom_harmonic hp0 hp1).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp0.le
      (pow_nonneg (sub_nonneg.mpr hp1) n)) (harmonic_nonneg n)),
      Real.norm_of_nonneg (harmonic_nonneg n), mul_comm])
  exact ⟨h.1, by rw [h.2, hmeas, tsum_geom_harmonic hp0 hp1]⟩

private lemma altHittingTime_fiber_toNat [DecidableEq B] (g : R → B)
    (x : X) (y : R) (alt : ℕ → R) (null : ℕ → X × R)
    (hlt : seqHitting0 {y' : R | g y' = g y} alt < ⊤) :
    altHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) ≠ ⊤ ∧
      (altHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null))).toNat =
        (seqHitting0 {y' : R | g y' = g y} alt).toNat + 1 := by
  set m := (seqHitting0 {y' : R | g y' = g y} alt).toNat
  have hseq : seqHitting0 {y' : R | g y' = g y} alt = m := seqHitting0_eq_toNat_of_lt_top hlt
  have hcoe : altHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) =
      ((m + 1 : ℕ) : ℕ∞) := by
    rw [altHittingTime_fiber_eq, hseq]
    norm_cast
  exact ⟨hcoe ▸ ENat.natCast_ne_top _, by rw [hcoe, ENat.toNat_natCast]⟩

private lemma nullHittingTime_fiber_toNat [DecidableEq B] (g : R → B)
    (x : X) (y : R) (alt : ℕ → R) (null : ℕ → X × R)
    (hlt : seqHitting0 {z : X × R | g z.2 = g y} null < ⊤) :
    nullHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) ≠ ⊤ ∧
      (nullHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null))).toNat =
        (seqHitting0 {z : X × R | g z.2 = g y} null).toNat + 1 := by
  set m := (seqHitting0 {z : X × R | g z.2 = g y} null).toNat
  have hseq : seqHitting0 {z : X × R | g z.2 = g y} null = m := seqHitting0_eq_toNat_of_lt_top hlt
  have hcoe : nullHittingTime (annotationCritic g) (fiberSampleEmbed X R x y (alt, null)) =
      ((m + 1 : ℕ) : ℕ∞) := by
    rw [nullHittingTime_fiber_eq, hseq]
    norm_cast
  exact ⟨hcoe ▸ ENat.natCast_ne_top _, by rw [hcoe, ENat.toNat_natCast]⟩

private lemma fiber_pearson_integrable_and_integral [Finite X] [Finite R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) {x : X} {y : R}
    (hx : P x ≠ 0) (hy : k x y ≠ 0) :
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace R := ⊤
    let μAlt : Measure (ℕ → R) := Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure
    let μNull : Measure (ℕ → X × R) :=
      Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure
    Integrable (fun q ↦ pearsonPayment (annotationCritic g) (fiberSampleEmbed X R x y q))
      (μAlt.prod μNull) ∧
    (∫ q, pearsonPayment (annotationCritic g) (fiberSampleEmbed X R x y q)
        ∂(μAlt.prod μNull)) =
      (((k x).map g) (g y)).toReal /
        (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal - 1 := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let μAlt : Measure (ℕ → R) := Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure
  let μNull : Measure (ℕ → X × R) :=
    Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure
  let S_alt : Set R := {y' : R | g y' = g y}
  let S_null : Set (X × R) := {z : X × R | g z.2 = g y}
  have hpos := fiber_match_pos_of_ne_zero P k g hx hy
  set qx : ℝ := (((k x).map g) (g y)).toReal
  set pa : ℝ := (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal
  have hpa_le1 : pa ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _)
  have hmeas_null : ((jointTaskReturn P k).toMeasure S_null).toReal = pa :=
    null_measure_eq P k g y
  have hlin := integrable_and_integral_seqHitting0 (jointTaskReturn P k).toMeasure
    MeasurableSet.of_discrete (hmeas_null ▸ hpos.2) (fun n : ℕ ↦ (n : ℝ)) (by
      rw [hmeas_null]
      refine (summable_geom_coe hpos.2 hpa_le1).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n), mul_comm])
  have hlin_int : (∫ null,
      if seqHitting0 S_null null ≠ ⊤ then ((seqHitting0 S_null null).toNat : ℝ) else 0 ∂μNull) =
      (1 - pa) / pa := by
    rw [hlin.2, hmeas_null, tsum_geom_coe hpos.2 hpa_le1]
  let fNull : (ℕ → X × R) → ℝ := fun null ↦
    if seqHitting0 S_null null ≠ ⊤ then ((seqHitting0 S_null null).toNat : ℝ) else 0
  let uGate : (ℕ → R) → ℝ := fun alt ↦ if alt 0 ∈ S_alt then 1 else 0
  let uFail : (ℕ → R) → ℝ := fun alt ↦ if alt 0 ∈ S_alt then 0 else -1
  have huGate_int : Integrable uGate μAlt :=
    Integrable.of_bound (Measurable.ite (measurable_pi_apply 0 MeasurableSet.of_discrete)
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun alt ↦ by
      dsimp only [uGate]; split_ifs <;> norm_num)
  have huFail_sub : uFail = fun alt ↦ uGate alt - 1 := by
    ext alt; dsimp only [uFail, uGate]; split_ifs <;> ring
  have huFail_int : Integrable uFail μAlt := huFail_sub ▸ huGate_int.sub (integrable_const 1)
  have huGate_val : (∫ alt, uGate alt ∂μAlt) = qx := by
    have hset : (fun alt : ℕ → R ↦ uGate alt) =
        Set.indicator ((fun alt : ℕ → R ↦ alt 0) ⁻¹' S_alt) (fun _ ↦ (1 : ℝ)) := by
      ext alt; simp [uGate, Set.indicator]
    have hmp : Measure.map (fun alt : ℕ → R ↦ alt 0) μAlt = (k x).toMeasure :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (k x).toMeasure) 0).map_eq
    rw [hset, integral_indicator (measurable_pi_apply 0 MeasurableSet.of_discrete),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmp,
      alt_measure_eq k g x y]
  have huFail_val : (∫ alt, uFail alt ∂μAlt) = qx - 1 := by
    rw [huFail_sub, integral_sub huGate_int (integrable_const 1), huGate_val, integral_const]
    simp
  let G : (ℕ → R) × (ℕ → X × R) → ℝ := fun q ↦ uGate q.1 * fNull q.2 + uFail q.1
  have hG_int : Integrable G (μAlt.prod μNull) :=
    (huGate_int.mul_prod hlin.1).add (huFail_int.comp_fst μNull)
  have hG_val : (∫ q, G q ∂(μAlt.prod μNull)) = qx / pa - 1 := by
    rw [integral_add (huGate_int.mul_prod hlin.1) (huFail_int.comp_fst μNull)]
    erw [integral_prod_mul uGate fNull, integral_fun_fst uFail]
    have huniv : μNull.real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, one_smul, huGate_val, hlin_int, huFail_val]
    have hpa0 : pa ≠ 0 := hpos.2.ne'
    field_simp
    ring
  have hae_null : ∀ᵐ null ∂μNull, seqHitting0 S_null null < ⊤ :=
    ae_seqHitting0_lt_top (jointTaskReturn P k).toMeasure MeasurableSet.of_discrete
      (hmeas_null ▸ hpos.2)
  have hae_eq : (fun q : (ℕ → R) × (ℕ → X × R) ↦
      pearsonPayment (annotationCritic g) (fiberSampleEmbed X R x y q)) =ᵐ[μAlt.prod μNull] G := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_null]
      with ⟨alt, null⟩ hlt
    have hne : seqHitting0 S_null null ≠ ⊤ := hlt.ne
    obtain ⟨hnt_ne, htoNat⟩ := nullHittingTime_fiber_toNat g x y alt null hlt
    dsimp only [pearsonPayment, G, uGate, uFail, fNull, S_null]
    by_cases h0 : g (alt 0) = g y
    · have h0' : annotationCritic g ((fiberSampleEmbed X R x y (alt, null)).anchor,
          (fiberSampleEmbed X R x y (alt, null)).altSeq 0) = true :=
        decide_eq_true h0.symm
      have h0mem : alt 0 ∈ S_alt := h0
      rw [ite_eq_left h0', ite_eq_left hnt_ne, htoNat, ite_eq_left h0mem, ite_eq_left hne,
        ite_eq_left h0mem]
      simp
    · have h0' : annotationCritic g ((fiberSampleEmbed X R x y (alt, null)).anchor,
          (fiberSampleEmbed X R x y (alt, null)).altSeq 0) ≠ true := by
        simpa [fiberSampleEmbed, annotationCritic_apply] using Ne.symm h0
      have h0mem : alt 0 ∉ S_alt := h0
      rw [ite_eq_right h0', ite_eq_right h0mem, ite_eq_right h0mem]
      ring
  exact ⟨hG_int.congr hae_eq.symm, (integral_congr_ae hae_eq).trans hG_val⟩

private lemma fiber_kl_integrable_and_integral [Finite X] [Finite R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) {x : X} {y : R}
    (hx : P x ≠ 0) (hy : k x y ≠ 0) :
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace R := ⊤
    let μAlt : Measure (ℕ → R) := Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure
    let μNull : Measure (ℕ → X × R) :=
      Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure
    Integrable (fun q ↦ klPayment (annotationCritic g) (fiberSampleEmbed X R x y q))
      (μAlt.prod μNull) ∧
    (∫ q, klPayment (annotationCritic g) (fiberSampleEmbed X R x y q) ∂(μAlt.prod μNull)) =
      Real.log ((((k x).map g) (g y)).toReal /
        (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal) := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let μAlt : Measure (ℕ → R) := Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure
  let μNull : Measure (ℕ → X × R) :=
    Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure
  let S_alt : Set R := {y' : R | g y' = g y}
  let S_null : Set (X × R) := {z : X × R | g z.2 = g y}
  have hpos := fiber_match_pos_of_ne_zero P k g hx hy
  set qx : ℝ := (((k x).map g) (g y)).toReal
  set pa : ℝ := (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal
  have halt := hitting0_harmonic_integrable_and_integral (k x).toMeasure
    MeasurableSet.of_discrete (alt_measure_eq k g x y) hpos.1
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))
  have hnull := hitting0_harmonic_integrable_and_integral (jointTaskReturn P k).toMeasure
    MeasurableSet.of_discrete (null_measure_eq P k g y) hpos.2
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one _ _))
  let fAlt : (ℕ → R) → ℝ := fun alt ↦
    if seqHitting0 S_alt alt ≠ ⊤ then harmonic (seqHitting0 S_alt alt).toNat else 0
  let fNull : (ℕ → X × R) → ℝ := fun null ↦
    if seqHitting0 S_null null ≠ ⊤ then harmonic (seqHitting0 S_null null).toNat else 0
  let G : (ℕ → R) × (ℕ → X × R) → ℝ := fun q ↦ fNull q.2 - fAlt q.1
  have hG_int : Integrable G (μAlt.prod μNull) :=
    (hnull.1.comp_snd μAlt).sub (halt.1.comp_fst μNull)
  have hG_val : (∫ q, G q ∂(μAlt.prod μNull)) = Real.log (qx / pa) := by
    rw [integral_sub (hnull.1.comp_snd μAlt) (halt.1.comp_fst μNull)]
    erw [integral_fun_snd fNull, integral_fun_fst fAlt]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hnull.2, halt.2, Real.log_div hpos.1.ne' hpos.2.ne']
    ring
  have hae_alt : ∀ᵐ alt ∂μAlt, seqHitting0 S_alt alt < ⊤ :=
    ae_seqHitting0_lt_top (k x).toMeasure MeasurableSet.of_discrete
      ((alt_measure_eq k g x y).symm ▸ hpos.1)
  have hae_null : ∀ᵐ null ∂μNull, seqHitting0 S_null null < ⊤ :=
    ae_seqHitting0_lt_top (jointTaskReturn P k).toMeasure MeasurableSet.of_discrete
      ((null_measure_eq P k g y).symm ▸ hpos.2)
  have hae_eq : (fun q : (ℕ → R) × (ℕ → X × R) ↦
      klPayment (annotationCritic g) (fiberSampleEmbed X R x y q)) =ᵐ[μAlt.prod μNull] G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_alt,
      Measure.quasiMeasurePreserving_snd.ae hae_null] with ⟨alt, null⟩ h1 h2
    obtain ⟨h1_ne, h1_toNat⟩ := altHittingTime_fiber_toNat g x y alt null h1
    obtain ⟨h2_ne, h2_toNat⟩ := nullHittingTime_fiber_toNat g x y alt null h2
    dsimp only [klPayment, G, fAlt, fNull, S_alt, S_null]
    rw [ite_eq_left ⟨h1_ne, h2_ne⟩, h1_toNat, h2_toNat, ite_eq_left h1.ne, ite_eq_left h2.ne]
    simp
  exact ⟨hG_int.congr hae_eq.symm, (integral_congr_ae hae_eq).trans hG_val⟩

private lemma integrable_replicationPayment [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) (w : ReplicationSample X R → ℝ)
    (hw_meas : Measurable w)
    (hw_fib : ∀ (x : X) (y : R), P x ≠ 0 → k x y ≠ 0 →
      let _ : MeasurableSpace X := ⊤
      let _ : MeasurableSpace R := ⊤
      Integrable (fun q ↦ w (fiberSampleEmbed X R x y q))
        ((Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure).prod
          (Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure))) :
    Integrable w (replicationMeasure P k) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  rw [replicationMeasure]
  refine integrable_sum_measure (fun xy ↦ ?_) Summable.of_finite
  by_cases hzero : P xy.1 * k xy.1 xy.2 = 0
  · rw [hzero, zero_smul]; exact integrable_zero_measure
  · obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hzero
    refine Integrable.smul_measure ?_
      (ENNReal.mul_ne_top (P.apply_ne_top _) ((k xy.1).apply_ne_top _))
    rw [integrable_map_measure hw_meas.aestronglyMeasurable
      (measurable_fiberSampleEmbed X R xy.1 xy.2).aemeasurable]
    exact hw_fib xy.1 xy.2 hx hy

private lemma integral_replicationPayment [Fintype X] [Fintype R]
    (P : PMF X) (k : X → PMF R) (w : ReplicationSample X R → ℝ)
    (hw_meas : Measurable w) (hw_int : Integrable w (replicationMeasure P k))
    (f : X → R → ℝ)
    (hw_fib : ∀ (x : X) (y : R), P x ≠ 0 → k x y ≠ 0 →
      let _ : MeasurableSpace X := ⊤
      let _ : MeasurableSpace R := ⊤
      (∫ q, w (fiberSampleEmbed X R x y q)
        ∂((Measure.infinitePi fun _ : ℕ ↦ (k x).toMeasure).prod
          (Measure.infinitePi fun _ : ℕ ↦ (jointTaskReturn P k).toMeasure))) = f x y) :
    (∫ ω, w ω ∂(replicationMeasure P k)) =
      ∑ x : X, ∑ y : R, (P x).toReal * (k x y).toReal * f x y := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  rw [replicationMeasure, integral_sum_measure (by rw [← replicationMeasure]; exact hw_int),
    tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul]
  by_cases hzero : P x * k x y = 0
  · rcases mul_eq_zero.mp hzero with h | h <;> simp [h]
  · obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hzero
    rw [integral_map (measurable_fiberSampleEmbed X R x y).aemeasurable
      hw_meas.aestronglyMeasurable, hw_fib x y hx hy, mul_assoc]

/-- Integrability of the Pearson collision payment (`\label{thm:replication}`,
`integrable_W_chiSquared`). -/
theorem integrable_pearsonPayment [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) {c : R × R → Bool} (hc : IsEquivCritic c) :
    Integrable (pearsonPayment c) (replicationMeasure P k) := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
  exact integrable_replicationPayment P k _ (measurable_pearsonPayment _)
    fun x y hx hy ↦ (fiber_pearson_integrable_and_integral P k g hx hy).1

/-- Integrability of the KL two-clock payment (`\label{thm:replication}`,
`integrable_W_KL`). -/
theorem integrable_klPayment [Finite X] [Finite R]
    (P : PMF X) (k : X → PMF R) {c : R × R → Bool} (hc : IsEquivCritic c) :
    Integrable (klPayment c) (replicationMeasure P k) := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨n, g, _, rfl⟩ := exists_fin_annotation_of_isEquivCritic hc
  exact integrable_replicationPayment P k _ (measurable_klPayment _)
    fun x y hx hy ↦ (fiber_kl_integrable_and_integral P k g hx hy).1

private lemma pearsonScore_annotationCritic_eq_sum [Fintype X] [Fintype R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonScore (annotationCritic g) P k =
      ∑ x : X, ∑ y : R,
        (P x).toReal * (k x y).toReal *
          ((((k x).map g) (g y)).toReal /
            (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal - 1) := by
  rw [pearsonScore_of_isEquivCritic (isEquivCritic_annotationCritic g)]
  exact integral_replicationPayment P k _ (measurable_pearsonPayment _)
    (integrable_pearsonPayment P k (isEquivCritic_annotationCritic g)) _
    fun x y hx hy ↦ (fiber_pearson_integrable_and_integral P k g hx hy).2

private lemma klScore_annotationCritic_eq_sum [Fintype X] [Fintype R] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) :
    klScore (annotationCritic g) P k =
      ∑ x : X, ∑ y : R,
        (P x).toReal * (k x y).toReal *
          Real.log ((((k x).map g) (g y)).toReal /
            (((jointTaskReturn P fun x' ↦ (k x').map g).map Prod.snd) (g y)).toReal) := by
  rw [klScore_of_isEquivCritic (isEquivCritic_annotationCritic g)]
  exact integral_replicationPayment P k _ (measurable_klPayment _)
    (integrable_klPayment P k (isEquivCritic_annotationCritic g)) _
    fun x y hx hy ↦ (fiber_kl_integrable_and_integral P k g hx hy).2

private lemma sum_fiberwise_channel [Fintype R] [Fintype B]
    (μ : PMF R) (g : R → B) (f : B → ℝ) :
    (∑ y : R, (μ y).toReal * f (g y)) = ∑ a : B, ((μ.map g) a).toReal * f a := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g (fun y ↦ (μ y).toReal * f (g y))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ y ∈ Finset.univ.filter (fun y : R ↦ g y = a),
      (μ y).toReal * f (g y) = (μ y).toReal * f a := fun y hy ↦ by
    rw [(Finset.mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_filter,
    ENNReal.toReal_sum (fun y _ ↦ by
      split_ifs
      · exact μ.apply_ne_top y
      · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : g y = a <;> simp [h, Ne.symm]

/-- Pearson unbiasedness (`\label{thm:replication}`, `u_chiSquared_annotation`): for every finite
task alphabet `X`, finite return alphabet `R`, finite annotation alphabet `B`, channel `k`, and
annotation map `g : R → B`, with $A = g(Y)$,
$$u_{\chi^2}(c_g; P, k) = I_{\chi^2}(X; A).$$ -/
theorem pearsonScore_annotationCritic [Fintype X] [Finite R] [Fintype B] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonScore (annotationCritic g) P k =
      pearsonMutualInfo (jointTaskReturn P fun x ↦ (k x).map g) := by
  let _ := Fintype.ofFinite R
  let kA : X → PMF B := fun x ↦ (k x).map g
  let lawXA : PMF (X × B) := jointTaskReturn P kA
  have hsum : pearsonScore (annotationCritic g) P k =
      ∑ x : X, ∑ a : B,
        (P x).toReal * (kA x a).toReal *
          ((kA x a).toReal / (lawXA.map Prod.snd a).toReal - 1) := by
    rw [pearsonScore_annotationCritic_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (sum_fiberwise_channel (k x) g
      (fun a ↦ (kA x a).toReal / (lawXA.map Prod.snd a).toReal - 1))
  have hsplit : pearsonScore (annotationCritic g) P k =
      (∑ x : X, ∑ a : B,
        (P x).toReal * (kA x a).toReal *
          ((kA x a).toReal / (lawXA.map Prod.snd a).toReal)) - 1 := by
    rw [hsum]
    simp_rw [mul_sub_left_distrib, mul_one, Finset.sum_sub_distrib]
    congr 1
    simp_rw [← Finset.mul_sum, pmf_toReal_sum_univ (kA _), mul_one, pmf_toReal_sum_univ P]
  rw [hsplit, pearsonMutualInfo_eq_sum_pos]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hxa : (lawXA (x, a)).toReal = (P x).toReal * (kA x a).toReal := by
    rw [jointTaskReturn_apply, ENNReal.toReal_mul]
  rw [jointTaskReturn_fst_toReal P kA x, hxa]
  by_cases hpos : 0 < (P x).toReal * (lawXA.map Prod.snd a).toReal
  · rw [ite_eq_left hpos]
    obtain ⟨hx0, ha0⟩ := mul_ne_zero_iff.mp hpos.ne'
    dsimp only [lawXA, kA] at ha0 ⊢
    field_simp
  · rw [ite_eq_right hpos]
    rcases mul_eq_zero.mp (le_antisymm (not_lt.mp hpos)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) with hx0 | ha0
    · simp [hx0]
    · simp [hxa ▸ apply_toReal_eq_zero_of_snd ha0 x]

/-- Pearson collision-ratio identity (`\label{thm:replication}`, `u_chiSquared_collision_ratio`):
$$u_{\chi^2}(c_g; P, k) =
  \left(\sum_{a : p_A(a) > 0} \frac{\Pr(A = a, A' = a)}{p_A(a)}\right) - 1,$$
where $A = g(Y)$ and $A' = g(\widetilde{Y}_1)$ are annotations of independent same-task
replications. -/
theorem pearsonScore_annotationCritic_eq_collision_ratio [Finite X] [Finite R] [Fintype B]
    [DecidableEq B] (P : PMF X) (k : X → PMF R) (g : R → B) :
    pearsonScore (annotationCritic g) P k =
      (∑ a : B,
        if 0 < ((jointTaskReturn P fun x ↦ (k x).map g).map Prod.snd a).toReal then
          (jointPeerReturns P (fun x ↦ (k x).map g) (fun x ↦ (k x).map g) (a, a)).toReal /
            ((jointTaskReturn P fun x ↦ (k x).map g).map Prod.snd a).toReal
        else 0) - 1 := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite R
  let kA : X → PMF B := fun x ↦ (k x).map g
  let lawXA : PMF (X × B) := jointTaskReturn P kA
  rw [pearsonScore_annotationCritic, pearsonMutualInfo_eq_sum_pos]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcol : (jointPeerReturns P kA kA (a, a)).toReal =
      ∑ x : X, (P x).toReal * (kA x a).toReal ^ 2 := by
    rw [jointPeerReturns_def, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (P.apply_ne_top x) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_eq_single a]
    · simp [PMF.map_apply, ENNReal.toReal_mul, sq]
    · intro b hb; simp [PMF.map_apply, hb.symm]
  by_cases ha : 0 < (lawXA.map Prod.snd a).toReal
  · rw [ite_eq_left ha, hcol, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jointTaskReturn_fst_toReal P kA x, jointTaskReturn_apply, ENNReal.toReal_mul]
    by_cases hx : 0 < (P x).toReal
    · rw [ite_eq_left (mul_pos hx ha)]
      have hx0 : (P x).toReal ≠ 0 := hx.ne'
      have ha0 : (lawXA.map Prod.snd a).toReal ≠ 0 := ha.ne'
      dsimp only [lawXA, kA] at ha0 ⊢
      field_simp
    · have hx0 : (P x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
      rw [ite_eq_right (by simp [hx0]), hx0]; simp
  · rw [ite_eq_right ha]
    have ha0 : (lawXA.map Prod.snd a).toReal = 0 :=
      le_antisymm (not_lt.mp ha) ENNReal.toReal_nonneg
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hzero : (lawXA.map Prod.fst x).toReal * (lawXA.map Prod.snd a).toReal = 0 :=
      mul_eq_zero_of_right _ ha0
    rw [ite_eq_right (by rw [hzero]; exact lt_irrefl 0)]

/-- Shannon KL unbiasedness (`\label{thm:replication}`, `u_KL_annotation`): for every finite task
alphabet `X`, finite return alphabet `R`, finite annotation alphabet `B`, channel `k`, and
annotation map `g : R → B`, with $A = g(Y)$,
$$u_{\mathrm{KL}}(c_g; P, k) = I(X; A).$$ -/
theorem klScore_annotationCritic [Fintype X] [Finite R] [Fintype B] [DecidableEq B]
    (P : PMF X) (k : X → PMF R) (g : R → B) :
    klScore (annotationCritic g) P k =
      shannonMutualInfo (jointTaskReturn P fun x ↦ (k x).map g) := by
  let _ := Fintype.ofFinite R
  let kA : X → PMF B := fun x ↦ (k x).map g
  let lawXA : PMF (X × B) := jointTaskReturn P kA
  have hsum : klScore (annotationCritic g) P k =
      ∑ x : X, ∑ a : B,
        (P x).toReal * (kA x a).toReal *
          Real.log ((kA x a).toReal / (lawXA.map Prod.snd a).toReal) := by
    rw [klScore_annotationCritic_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (sum_fiberwise_channel (k x) g
      (fun a ↦ Real.log ((kA x a).toReal / (lawXA.map Prod.snd a).toReal)))
  rw [hsum, shannonMutualInfo_eq_sum_pos]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [jointTaskReturn_fst_toReal P kA x, jointTaskReturn_apply, ENNReal.toReal_mul]
  by_cases hpos : 0 < (P x).toReal * (kA x a).toReal
  · rw [ite_eq_left hpos]
    have hx0 : (P x).toReal ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').1
    dsimp only [lawXA, kA]
    congr 2; field_simp
  · rw [ite_eq_right hpos]
    have hzero : (P x).toReal * (kA x a).toReal = 0 :=
      le_antisymm (not_lt.mp hpos) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [hzero, zero_mul]

end ReplicationTheorem

end Papers.arxiv_2609_20789

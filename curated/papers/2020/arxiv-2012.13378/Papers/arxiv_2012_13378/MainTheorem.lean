module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.FullyParallelBound
import Papers.arxiv_2012_13378.PruningAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SSC Decoding Latency under Limited Parallelism (Main Theorem and Consequences)

This module proves the main theorem (, `\eqref{eq:mainres}`) and
its direct consequences from Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith,
*Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
(`arXiv:2012.13378v1`), strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_le`,
  `Papers.arxiv_2012_13378.IsBMSChannel.sscTreeLatency_polarInfoSet_le`,
  `sscTreeLatency_polarInfoSet_ninety_le`: **Theorem 1**: uniform $O(N^{1 - 1/\mu}) + (2 +
  \varepsilon)\frac{N}{P}
  \log_2\log_2\frac{N}{P}$ upper bound on SSC latency with $P$ processing elements.
- `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_fullySerial_le`,
  `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_semiParallel_opt_le`,
  `Papers.arxiv_2012_13378.semiParallel_lower_exponent_dominates`: Section I/III consequences for
  fully-serial ($P = 1$), semi-parallel ($P = \lceil N^{1/\mu}\rceil$), and optimality of $1/\mu$.
- `Papers.arxiv_2012_13378.nonvacuity_bec_half_ssc_theorem1`,
  `Papers.arxiv_2012_13378.nonvacuity_bsc_eighth_ssc_theorem1`,
  `Papers.arxiv_2012_13378.nonvacuity_bawgnc_one_ssc_theorem1`: joint non-vacuity witnesses on
  $\mathrm{BEC}(1/2)$, $\mathrm{BSC}(1/8)$, and $\mathrm{BAWGNC}(1)$.

## Source correspondence

- `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_le`,
  `Papers.arxiv_2012_13378.IsBMSChannel.sscTreeLatency_polarInfoSet_le`,
  `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_ninety_le` ↔ Theorem 1
  (, `\eqref{eq:mainres}`).
- `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_fullySerial_le` ↔ `\eqref{eq:constant}`.
- `Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_semiParallel_opt_le`,
  `Papers.arxiv_2012_13378.semiParallel_lower_exponent_dominates` ↔ Section III semi-parallel
  threshold $P \sim N^{1/\mu}$.

## Formalization Notes

See `Papers/arxiv_2012_13378/DecodingSchedule.lean` and `Papers/arxiv_2012_13378/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_13378

open scoped BigOperators
open Filter Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

noncomputable section

/-! ### Case A / Case B / Case C Assembly and Main Theorem (Theorem 1) -/

private lemma two_pow_sub_splitDepth_le_self {n P : ℕ} (hP : 1 ≤ P) :
    2 ^ (n - splitDepth n P) ≤ P := by
  have hd_le : splitDepth n P ≤ n := splitDepth_le hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hceil : Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) ≤ (splitDepth n P : ℝ) := by
    rw [splitDepth_def]; exact Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ n / (P : ℝ) ≤ (2 : ℝ) ^ splitDepth n P := by
    calc (2 : ℝ) ^ n / (P : ℝ) = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (splitDepth n P : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ splitDepth n P := Real.rpow_natCast 2 _
  have hmul : (2 : ℝ) ^ (n - splitDepth n P) * (2 : ℝ) ^ splitDepth n P ≤
      (P : ℝ) * (2 : ℝ) ^ splitDepth n P := by
    rw [← pow_add, Nat.sub_add_cancel hd_le, mul_comm (P : ℝ)]
    exact (div_le_iff₀ hP_pos).mp hrpow
  exact_mod_cast le_of_mul_le_mul_right hmul (by positivity)

private lemma sum_range_two_pow_le_self (m : ℕ) : (∑ j ∈ Finset.range m, 2 ^ j) ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma caseAC_top_segment_le {μ c_unp ε p_e γ₁ γ₂ c₁ c₂ : ℝ}
    {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] {n P : ℕ}
    (hP : 1 ≤ P)
    (hc_unp_root : ∀ {m : ℕ}, 1 ≤ m →
      ((Finset.univ.filter fun b : Fin m → Bool ↦
          polarBhattacharyya W b ∈
            Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * unpolarizedExpFactor μ γ₁)))
              (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * unpolarizedExpFactor μ γ₁)))).card : ℝ) ≤
        c_unp * (2 : ℝ) ^ ((m : ℝ) * (1 - (1 - γ₁) / μ)))
    (hc_unp_sub : ∀ {d m : ℕ} (v : Fin d → Bool), 1 ≤ m →
      ((Finset.univ.filter fun b : Fin m → Bool ↦
          polarBhattacharyya (polarSyntheticChannel W v) b ∈
            Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * unpolarizedExpFactor μ γ₂)))
              (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * unpolarizedExpFactor μ γ₂)))).card : ℝ) ≤
        c_unp * (2 : ℝ) ^ ((m : ℝ) * (1 - (1 - γ₂) / μ)))
    (hc_unp_pos : 0 < c_unp)
    (hunp_sub : ∀ {d k : ℕ}, d + k < n → ∀ (v : Fin d → Bool) (u : Fin k → Bool),
      u ∈ unprunedNodesAtDepth
        (polarInfoSet (p_e / (2 : ℝ) ^ d) (polarSyntheticChannel W v) (n - d)) k →
      polarBhattacharyya (polarSyntheticChannel W v) u ∈
        Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3))
    (hk :
      let L := Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
      let LL := Real.logb 2 L
      let k₁ := ⌈c₁ * LL⌉₊
      let k₂ := ⌈c₂ * LL⌉₊
      let d := splitDepth n P
      1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ < d ∧ 2 * P ≤ 2 ^ n ∧
      (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₁ : ℝ) * unpolarizedExpFactor μ γ₁)) ≤
        1 / ((2 : ℝ) ^ n) ^ 3 ∧
      (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₂ : ℝ) * unpolarizedExpFactor μ γ₂)) ≤
        1 / ((2 : ℝ) ^ n) ^ 3 ∧
      ∀ ⦃M₁ M₂ : ℕ⦄,
        (M₁ : ℝ) ≤ c_unp * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) →
        (M₂ : ℝ) ≤ c_unp ^ 2 * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
            (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) →
        ((2 : ℝ) ^ (k₁ + 1) + (k₁ : ℝ) * ((2 : ℝ) ^ n / (P : ℝ))) +
          (M₁ : ℝ) * ((2 : ℝ) ^ (k₂ + 1) +
            (k₂ : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)))) +
          (M₂ : ℝ) * ((2 : ℝ) ^ (d - (k₁ + k₂) + 1) +
            ((d - (k₁ + k₂) : ℕ) : ℝ) *
              ((2 : ℝ) ^ n / ((2 : ℝ) ^ (k₁ + k₂) * (P : ℝ)))) ≤
          (2 + ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) * LL) :
    (sscSegmentLatency (polarInfoSet p_e W n) P 0 (splitDepth n P) : ℝ) ≤
      (2 + ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) *
        Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  dsimp only at hk
  rcases hk with ⟨hk₁_pos, hk₂_pos, hkd, _, hthr₁, hthr₂, hasym⟩
  set L := Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
  set LL := Real.logb 2 L
  set k₁ := ⌈c₁ * LL⌉₊
  set k₂ := ⌈c₂ * LL⌉₊
  set d := splitDepth n P
  set A := polarInfoSet p_e W n
  have hd_le : d ≤ n := splitDepth_le hP
  have hk₁k₂_le : k₁ + k₂ ≤ n := hkd.le.trans hd_le
  have hk₁_lt : k₁ < n := by omega
  have hseg : sscSegmentLatency A P 0 d =
      sscSegmentLatency A P 0 k₁ + sscSegmentLatency A P k₁ (k₁ + k₂) +
        sscSegmentLatency A P (k₁ + k₂) d :=
    sscSegmentLatency_eq_add₃ (Nat.zero_le k₁) (Nat.le_add_right k₁ k₂) hkd.le A P
  set M₁ : ℕ := (unprunedNodesAtDepth A k₁).card
  set M₂ : ℕ := (unprunedNodesAtDepth A (k₁ + k₂)).card
  have hM₁_bd : (M₁ : ℝ) ≤ c_unp * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) := by
    let S₁ := Finset.univ.filter fun b : Fin k₁ → Bool ↦
      polarBhattacharyya W b ∈
        Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((k₁ : ℝ) * unpolarizedExpFactor μ γ₁)))
          (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₁ : ℝ) * unpolarizedExpFactor μ γ₁)))
    have hsub : unprunedNodesAtDepth A k₁ ⊆ S₁ := fun v hv ↦ by
      have hm := unpruned_root_polarBhattacharyya_mem_Icc W hk₁_lt hunp_sub hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hthr₁.trans hm.1, by linarith [hm.2]⟩
    have hcast : (M₁ : ℝ) ≤ (S₁.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hcast.trans (hc_unp_root hk₁_pos)
  have hM₂_step_bound : ∀ v : Fin k₁ → Bool,
      ((unprunedNodesAtDepth (subtreeInfoSet hk₁_lt.le A v) k₂).card : ℝ) ≤
        c_unp * (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) := fun v ↦ by
    let S₂ := Finset.univ.filter fun u : Fin k₂ → Bool ↦
      polarBhattacharyya (polarSyntheticChannel W v) u ∈
        Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((k₂ : ℝ) * unpolarizedExpFactor μ γ₂)))
          (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₂ : ℝ) * unpolarizedExpFactor μ γ₂)))
    have hsub : unprunedNodesAtDepth (subtreeInfoSet hk₁_lt.le A v) k₂ ⊆ S₂ := fun u hu ↦ by
      rw [subtreeInfoSet_polarInfoSet] at hu
      have hm := hunp_sub (by omega : k₁ + k₂ < n) v u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hthr₂.trans hm.1, by linarith [hm.2]⟩
    have hcast : ((unprunedNodesAtDepth (subtreeInfoSet hk₁_lt.le A v) k₂).card : ℝ) ≤
        (S₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hcast.trans (hc_unp_sub v hk₂_pos)
  set B₂ : ℕ := ⌊c_unp * (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ))⌋₊
  have hM₂_le_nat : M₂ ≤ M₁ * B₂ := by
    refine card_unprunedNodesAtDepth_le_mul_of_prefix_bound (Nat.le_add_right k₁ k₂)
      (unprunedNodesAtDepth A k₁) Finset.Subset.rfl fun v _hv ↦ ?_
    rw [card_filter_takePrefix_unprunedNodesAtDepth hk₁_lt.le hk₁k₂_le A v]
    exact Nat.le_floor (hM₂_step_bound v)
  have hM₂_bd : (M₂ : ℝ) ≤
      c_unp ^ 2 * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
        (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) := by
    have hB₂ : (B₂ : ℝ) ≤ c_unp * (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) :=
      Nat.floor_le (mul_nonneg hc_unp_pos.le (by positivity))
    have hcast : (M₂ : ℝ) ≤ (M₁ : ℝ) * (B₂ : ℝ) := by exact_mod_cast hM₂_le_nat
    calc (M₂ : ℝ) ≤ (M₁ : ℝ) * (B₂ : ℝ) := hcast
      _ ≤ (c_unp * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ))) *
            (c_unp * (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ))) :=
          mul_le_mul hM₁_bd hB₂ (Nat.cast_nonneg B₂) (by positivity)
      _ = c_unp ^ 2 * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
            (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) := by ring
  have h1 := sscSegmentLatency_top_le (n := n) (P := P) (k := k₁) hP hk₁_lt.le A
  have h2 := sscSegmentLatency_le_of_card_unpruned_le (n := n) (P := P) (d := k₁) (k := k₂)
    (M := M₁) hP hk₁k₂_le A le_rfl
  have h3_eq : sscSegmentLatency A P (k₁ + k₂) d =
      sscSegmentLatency A P (k₁ + k₂) ((k₁ + k₂) + (d - (k₁ + k₂))) := by
    rw [Nat.add_sub_cancel' hkd.le]
  have h3 := sscSegmentLatency_le_of_card_unpruned_le (n := n) (P := P) (d := k₁ + k₂)
    (k := d - (k₁ + k₂)) (M := M₂) hP (by omega) A le_rfl
  rw [← h3_eq] at h3
  have hsum : (sscSegmentLatency A P 0 d : ℝ) ≤
      ((2 : ℝ) ^ (k₁ + 1) + (k₁ : ℝ) * ((2 : ℝ) ^ n / (P : ℝ))) +
        (M₁ : ℝ) * ((2 : ℝ) ^ (k₂ + 1) + (k₂ : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)))) +
        (M₂ : ℝ) * ((2 : ℝ) ^ (d - (k₁ + k₂) + 1) +
          ((d - (k₁ + k₂) : ℕ) : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (k₁ + k₂) * (P : ℝ)))) := by
    rw [hseg, Nat.cast_add, Nat.cast_add]; linarith
  exact hsum.trans (hasym hM₁_bd hM₂_bd)

private lemma caseA_bottom_segment_le {μ c_sub c_lin300 p_e : ℝ}
    (hc_sub_pos : 0 < c_sub) (hc_lin300_pos : 0 < c_lin300)
    {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] {n P : ℕ}
    (hc_sub_at : ∀ (v : Fin (splitDepth n P) → Bool),
      (1 / (4 * μ)) * (n : ℝ) ≤ ((n - splitDepth n P : ℕ) : ℝ) →
      ∀ (B : Finset (Fin (n - splitDepth n P) → Bool)),
        (∀ j < n - splitDepth n P, ∀ u ∈ unprunedNodesAtDepth B j,
          polarBhattacharyya (polarSyntheticChannel W v) u ∈
            Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3)) →
        (sscTreeLatency B (2 ^ (n - splitDepth n P - 1)) : ℝ) ≤
          c_sub * ((2 : ℝ) ^ (n - splitDepth n P)) ^ (1 - 1 / μ))
    (hc_lin300_at :
      ((Finset.univ.filter fun b : Fin (splitDepth n P) → Bool ↦
          polarBhattacharyya W b ∈
            Set.Icc ((2 : ℝ) ^ (-300 * (splitDepth n P : ℝ)))
              (1 - (2 : ℝ) ^ (-300 * (splitDepth n P : ℝ)))).card : ℝ) ≤
        c_lin300 * (2 : ℝ) ^ ((splitDepth n P : ℝ) * (1 - 1 / μ)))
    (hunp_sub : ∀ {d k : ℕ}, d + k < n → ∀ (v : Fin d → Bool) (u : Fin k → Bool),
      u ∈ unprunedNodesAtDepth
        (polarInfoSet (p_e / (2 : ℝ) ^ d) (polarSyntheticChannel W v) (n - d)) k →
      polarBhattacharyya (polarSyntheticChannel W v) u ∈
        Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3))
    (hdims :
      let d := splitDepth n P
      1 ≤ P ∧ d < n ∧
      (2 : ℝ) ^ (-300 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 ∧
      (1 / (4 * μ)) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) ∧
      ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ) =
        ((2 : ℝ) ^ n) ^ (1 - 1 / μ)) :
    (sscSegmentLatency (polarInfoSet p_e W n) P (splitDepth n P) n : ℝ) ≤
      (c_lin300 * c_sub) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
  dsimp only at hdims
  rcases hdims with ⟨hP, hd_lt, hrel, hheight, hpow_eq⟩
  set d := splitDepth n P
  set A := polarInfoSet p_e W n
  have h2pow_pred : 2 ^ (n - d - 1) ≤ P := by
    have h1 : 2 ^ (n - d) ≤ P := two_pow_sub_splitDepth_le_self hP
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le (n - d) 1)).trans h1
  have hdepth_card : ((unprunedNodesAtDepth A d).card : ℝ) ≤
      c_lin300 * ((2 : ℝ) ^ d) ^ (1 - 1 / μ) := by
    let S := Finset.univ.filter fun v : Fin d → Bool ↦
      polarBhattacharyya W v ∈
        Set.Icc ((2 : ℝ) ^ (-300 * (d : ℝ))) (1 - (2 : ℝ) ^ (-300 * (d : ℝ)))
    have hsub : unprunedNodesAtDepth A d ⊆ S := fun v hv ↦ by
      have hm := unpruned_root_polarBhattacharyya_mem_Icc W hd_lt hunp_sub hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrel.trans hm.1, by linarith [hm.2]⟩
    have hcast : ((unprunedNodesAtDepth A d).card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    refine hcast.trans (hc_lin300_at.trans_eq ?_)
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
  have hsub_lat : ∀ v ∈ unprunedNodesAtDepth A d,
      (sscTreeLatency (subtreeInfoSet hd_lt.le A v) P : ℝ) ≤
        c_sub * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ) := fun v _ ↦ by
    rw [sscTreeLatency_eq_of_two_pow_pred_le h2pow_pred, subtreeInfoSet_polarInfoSet]
    refine hc_sub_at v hheight _ fun j hj u hu ↦ ?_
    exact hunp_sub (by omega : d + j < n) v u hu
  rw [sscSegmentLatency_eq_sum_subtree_sscTreeLatency hd_lt.le A P, Nat.cast_sum]
  calc (∑ v ∈ unprunedNodesAtDepth A d, (sscTreeLatency (subtreeInfoSet hd_lt.le A v) P : ℝ))
    _ ≤ ∑ _v ∈ unprunedNodesAtDepth A d, c_sub * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ) :=
        Finset.sum_le_sum hsub_lat
    _ = ((unprunedNodesAtDepth A d).card : ℝ) * (c_sub * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c_lin300 * ((2 : ℝ) ^ d) ^ (1 - 1 / μ)) *
          (c_sub * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ)) :=
        mul_le_mul hdepth_card le_rfl (by positivity) (by positivity)
    _ = (c_lin300 * c_sub) *
          (((2 : ℝ) ^ d) ^ (1 - 1 / μ) * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ)) := by ring
    _ = (c_lin300 * c_sub) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by rw [hpow_eq]

private lemma caseC_bottom_segment_le {μ c_lin4 ε p_e : ℝ} (hε : 0 < ε)
    {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) {n P : ℕ} (hP : 1 ≤ P)
    (h2P : 2 * P ≤ 2 ^ n)
    (hc_lin4_at :
      ((Finset.univ.filter fun b : Fin (splitDepth n P) → Bool ↦
          polarBhattacharyya W b ∈
            Set.Icc ((2 : ℝ) ^ (-4 * (splitDepth n P : ℝ)))
              (1 - (2 : ℝ) ^ (-4 * (splitDepth n P : ℝ)))).card : ℝ) ≤
        c_lin4 * (2 : ℝ) ^ ((splitDepth n P : ℝ) * (1 - 1 / μ)))
    (hunp_sub : ∀ {d k : ℕ}, d + k < n → ∀ (v : Fin d → Bool) (u : Fin k → Bool),
      u ∈ unprunedNodesAtDepth
        (polarInfoSet (p_e / (2 : ℝ) ^ d) (polarSyntheticChannel W v) (n - d)) k →
      polarBhattacharyya (polarSyntheticChannel W v) u ∈
        Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3))
    (hC :
      let d := splitDepth n P
      let L := Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
      (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) ∧
      (2 : ℝ) ^ (-4 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 ∧
      c_lin4 * ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * (2 * (P : ℝ)) ≤
        (ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) * Real.logb 2 L) :
    (sscSegmentLatency (polarInfoSet p_e W n) P (splitDepth n P) n : ℝ) ≤
      (ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) * Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  dsimp only at hC
  rcases hC with ⟨_, hrel, hc_bd⟩
  set d := splitDepth n P
  set A := polarInfoSet p_e W n
  have hd_le : d ≤ n := splitDepth_le hP
  rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
  · rw [hd_eq, sscSegmentLatency_self, Nat.cast_zero]
    have hLL := logb_two_logb_two_div_nonneg hP h2P
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    positivity
  · have hnat : sscSegmentLatency A P d n ≤ (unprunedNodesAtDepth A d).card * (2 * P) := by
      rw [sscSegmentLatency_eq_sum_card_of_two_pow_le (two_pow_sub_splitDepth_le hP) A,
        Finset.sum_Ico_eq_sum_range]
      calc (∑ j ∈ Finset.range (n - d), 2 * (unprunedNodesAtDepth A (d + j)).card)
        _ ≤ ∑ j ∈ Finset.range (n - d), 2 * ((unprunedNodesAtDepth A d).card * 2 ^ j) := by
            refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left 2 ?_
            have hprop := card_unprunedNodesAtDepth_le_card_mul_two_pow (Nat.le_add_right d j)
              (unprunedNodesAtDepth A d) Finset.Subset.rfl
            simpa only [Nat.add_sub_cancel_left] using hprop
        _ = (unprunedNodesAtDepth A d).card * (2 * ∑ j ∈ Finset.range (n - d), 2 ^ j) := by
            simp_rw [show ∀ j, 2 * ((unprunedNodesAtDepth A d).card * 2 ^ j) =
              (unprunedNodesAtDepth A d).card * (2 * 2 ^ j) by intro; ring]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (unprunedNodesAtDepth A d).card * (2 * 2 ^ (n - d)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (sum_range_two_pow_le_self (n - d)))
        _ ≤ (unprunedNodesAtDepth A d).card * (2 * P) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (two_pow_sub_splitDepth_le_self hP))
    have hdepth_card : ((unprunedNodesAtDepth A d).card : ℝ) ≤
        c_lin4 * ((2 : ℝ) ^ d) ^ (1 - 1 / μ) := by
      let S := Finset.univ.filter fun v : Fin d → Bool ↦
        polarBhattacharyya W v ∈
          Set.Icc ((2 : ℝ) ^ (-4 * (d : ℝ))) (1 - (2 : ℝ) ^ (-4 * (d : ℝ)))
      have hsub : unprunedNodesAtDepth A d ⊆ S := fun v hv ↦ by
        have hm := unpruned_root_polarBhattacharyya_mem_Icc W hd_lt hunp_sub hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrel.trans hm.1, by linarith [hm.2]⟩
      have hcast : ((unprunedNodesAtDepth A d).card : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      refine hcast.trans (hc_lin4_at.trans_eq ?_)
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
    have hcast : (sscSegmentLatency A P d n : ℝ) ≤
        ((unprunedNodesAtDepth A d).card : ℝ) * (2 * (P : ℝ)) := by exact_mod_cast hnat
    exact (hcast.trans (mul_le_mul_of_nonneg_right hdepth_card (by positivity))).trans hc_bd

/-- **Theorem 1: Latency of SSC Decoding with Limited
Parallelism**:
for any scaling-exponent upper bound $\mu$, there exists an absolute constant $c > 0$ (depending
only on $\mu$, and in particular independent of $N = 2^n$, $P$, $p_e$, $\varepsilon$, and $W$)
such that for every target block error probability $p_e \in (0, 1)$ and $\varepsilon > 0$, there
exists $n_0$ so that for all binary-input Markov channels `W : Kernel Bool Y`, all $n \ge n_0$,
and all processing element counts $1 \le P \le 2^{n - 1}$,
$$\mathrm{sscTreeLatency}(\mathcal{I}(p_e, W, n), P)
  \le c\,(2^n)^{1 - 1/\mu}
    + (2 + \varepsilon)\,\frac{2^n}{P}\log_2\log_2\frac{2^n}{P}.$$ -/
theorem sscTreeLatency_polarInfoSet_le {μ : ℝ} (hμ : IsScalingExponentUpperBound μ) :
    ∃ c > 0, ∀ {p_e : ℝ}, 0 < p_e → p_e < 1 → ∀ {ε : ℝ}, 0 < ε →
      ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W],
        ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
          (sscTreeLatency (polarInfoSet p_e W n) P : ℝ) ≤
            c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) +
              (2 + ε) * ((2 : ℝ) ^ n / (P : ℝ)) *
                Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  have hμ2 : 2 < μ := hμ.two_lt
  obtain ⟨c_sub, hc_sub_pos, hc_sub⟩ := exists_subtree_sscTreeLatency_le hμ
  obtain ⟨c_lin300, hc_lin300_pos, hc_lin300⟩ :=
    exists_card_unpolarized_linearExp_le hμ (ν := 300) (by norm_num)
  obtain ⟨c_lin4, _, hc_lin4⟩ :=
    exists_card_unpolarized_linearExp_le hμ (ν := 4) (by norm_num)
  obtain ⟨c_unp, hc_unp_pos, hc_unp⟩ := exists_card_unpolarized_doubleExp_le hμ
  set c : ℝ := max (c_lin300 * c_sub) (1 + c_sub)
  refine ⟨c, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {p_e} hpe0 hpe1 {ε} hε ↦ ?_⟩
  obtain ⟨n_rate, hn_rate⟩ :=
    exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc hpe0 hpe1
  obtain ⟨γ₁, γ₂, c₁, c₂, n_AC, hγ₁, hγ₂, _, _, hn_AC⟩ :=
    exists_nat_caseAC_top_pruning hμ2 hc_unp_pos hε
  obtain ⟨n_A2, hn_A2⟩ := exists_nat_caseA_bottom_dims hμ2
  obtain ⟨n_B, hn_B⟩ := exists_nat_caseB_top_bound hμ2
  obtain ⟨n_C, hn_C⟩ := exists_nat_caseC_bottom_bound hμ2 (by linarith [hc_sub_pos,
    (by positivity : (0 : ℝ) < c_lin4)] : 0 < c_lin4) hε
  refine ⟨max n_rate (max n_AC (max n_A2 (max n_B n_C))), fun {Y} _ W _ {n P} hn
      hP h2P ↦ ?_⟩
  have hn_r : n_rate ≤ n := (le_max_left _ _).trans hn
  have hn_ac : n_AC ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_a2 : n_A2 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_b : n_B ≤ n :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn
  have hn_c : n_C ≤ n :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn
  set A := polarInfoSet p_e W n
  set d := splitDepth n P
  have hd_le : d ≤ n := splitDepth_le hP
  have hdecomp : (sscTreeLatency A P : ℝ) =
      (sscSegmentLatency A P 0 d : ℝ) + (sscSegmentLatency A P d n : ℝ) := by
    rw [sscTreeLatency_eq_add_segment hd_le A P, Nat.cast_add]
  have hLL_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
    logb_two_logb_two_div_nonneg hP h2P
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  rw [hdecomp]
  rcases le_or_gt (P : ℝ) (((2 : ℝ) ^ n) ^ (99 / 100 : ℝ)) with hP99 | hP99_gt
  · have htop : (sscSegmentLatency A P 0 d : ℝ) ≤
        (2 + ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) *
          Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
      caseAC_top_segment_le W hP (fun hm ↦ hc_unp W hγ₁ hm)
        (fun v hm ↦ hc_unp (polarSyntheticChannel W v) hγ₂ hm) hc_unp_pos (hn_rate W hn_r)
        (hn_AC hn_ac hP hP99)
    rcases le_or_gt (P : ℝ) (((2 : ℝ) ^ n) ^ (1 / (2 * μ))) with hP_low | hP_hi
    · have hbot := caseC_bottom_segment_le hε W hP h2P (hc_lin4 W d) (hn_rate W hn_r)
        (hn_C hn_c hP hP_low)
      have hc_nn : 0 ≤ c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) :=
        mul_nonneg (lt_of_lt_of_le (by positivity) (le_max_right _ _)).le (by positivity)
      linarith
    · have hbot := caseA_bottom_segment_le hc_sub_pos hc_lin300_pos W
        (fun v ↦ hc_sub (polarSyntheticChannel W v)) (hc_lin300 W d) (hn_rate W hn_r)
        (hn_A2 hn_a2 hP_hi.le hP99)
      have htop_full : (sscSegmentLatency A P 0 d : ℝ) ≤
          (2 + ε) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
        have hdiff : (ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) ≥ 0 :=
          mul_nonneg (mul_nonneg (by positivity) (by positivity)) hLL_nn
        linarith
      have hbot_c : (c_lin300 * c_sub) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤
          c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith
  · have htop_B := (hn_B hn_b hP99_gt.le h2P).2
    have htop_seg : (sscSegmentLatency A P 0 d : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 - 1 / μ) :=
      (sscSegmentLatency_top_le (n := n) (P := P) (k := d) hP hd_le A).trans htop_B
    have hbot_seg : (sscSegmentLatency A P d n : ℝ) ≤ c_sub * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
      have hle_fp : (sscSegmentLatency A P d n : ℝ) ≤
          (sscTreeLatency A (2 ^ (n - 1)) : ℝ) := by
        exact_mod_cast sscSegmentLatency_le_sscTreeLatency_two_pow_pred
          (two_pow_sub_splitDepth_le hP) A
      have hm_ge : (1 / (4 * μ)) * (n : ℝ) ≤ (n : ℝ) := by
        have h4μ : 1 / (4 * μ) ≤ 1 :=
          (div_le_one (by linarith [hμ.pos])).mpr (by linarith [hμ.two_lt])
        exact mul_le_of_le_one_left (Nat.cast_nonneg n) h4μ
      exact hle_fp.trans (hc_sub W hm_ge A fun j hj u hu ↦
        unpruned_root_polarBhattacharyya_mem_Icc W hj (hn_rate W hn_r) hu)
    have hbot_c : (1 + c_sub) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤
        c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlog_nn : 0 ≤ (2 + ε) * ((2 : ℝ) ^ n / (P : ℝ)) *
        Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) hLL_nn
    linarith

/-- **BMS specialization of Theorem 1** including capacity-approaching code rates
$R(p_e, W, 2^n) \to \mathrm{channelInfoCapacity}(W)$ as $n \to \infty$. -/
theorem IsBMSChannel.sscTreeLatency_polarInfoSet_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) :
    ∃ c > 0, ∀ {p_e : ℝ}, 0 < p_e → p_e < 1 → ∀ {ε : ℝ}, 0 < ε →
      ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y} [IsMarkovKernel W],
        IsBMSChannel W →
          Filter.Tendsto (fun n ↦ polarCodeRate p_e W n)
            Filter.atTop (nhds (channelInfoCapacity W)) ∧
          ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
            (sscTreeLatency (polarInfoSet p_e W n) P : ℝ) ≤
              c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) +
                (2 + ε) * ((2 : ℝ) ^ n / (P : ℝ)) *
                  Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  obtain ⟨c, hc_pos, hc⟩ := Papers.arxiv_2012_13378.sscTreeLatency_polarInfoSet_le hμ
  refine ⟨c, hc_pos, fun {p_e} hpe0 hpe1 {ε} hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hc hpe0 hpe1 hε
  refine ⟨n₀, fun {Y} _ {W} _ hW ↦ ⟨?_, fun {n P} hn hP h2P ↦ hn₀ W hn hP h2P⟩⟩
  rw [← hW.symmetricCapacity_eq_channelInfoCapacity]
  exact tendsto_polarCodeRate_symmetricCapacity hμ W hpe0 hpe1

/-- **Absolute-constant specialization of Theorem 1 at $\mu = 90$** (proved unconditionally using
`isScalingExponentUpperBound_ninety`): there exists an absolute constant $c > 0$ independent of
$N, P, p_e, \varepsilon, W$ witnessing the Theorem 1 bound. -/
theorem sscTreeLatency_polarInfoSet_ninety_le :
    ∃ c > 0, ∀ {p_e : ℝ}, 0 < p_e → p_e < 1 → ∀ {ε : ℝ}, 0 < ε →
      ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W],
        ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
          (sscTreeLatency (polarInfoSet p_e W n) P : ℝ) ≤
            c * ((2 : ℝ) ^ n) ^ (1 - 1 / (90 : ℝ)) +
              (2 + ε) * ((2 : ℝ) ^ n / (P : ℝ)) *
                Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
  sscTreeLatency_polarInfoSet_le isScalingExponentUpperBound_ninety

/-! ### Part 4: Fully-Serial ($P = 1$) and Semi-Parallel ($P \sim N^{1/\mu}$) Consequences -/

/-- **Consequence (ii) (`\eqref{eq:constant}`): Fully-serial SSC decoding latency**:
for $P = 1$, for every $\varepsilon > 0$ and $p_e \in (0, 1)$, all sufficiently large $n$, and
every channel $W$, the SSC latency satisfies
$\mathrm{sscTreeLatency}(\mathcal{I}(p_e, W, n), 1) \le (2 + \varepsilon)\,2^n \log_2 n$. -/
theorem sscTreeLatency_polarInfoSet_fullySerial_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) {p_e : ℝ} (hpe0 : 0 < p_e) (hpe1 : p_e < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ},
      n₀ ≤ n →
      (sscTreeLatency (polarInfoSet p_e W n) 1 : ℝ) ≤
        (2 + ε) * (2 : ℝ) ^ n * Real.logb 2 (n : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := sscTreeLatency_polarInfoSet_le hμ
  obtain ⟨n₁, hn₁⟩ := hc hpe0 hpe1 (by positivity : 0 < ε / 2)
  have hlt1 : (2 : ℝ) ^ (-1 / μ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) hμ.pos)
  have hzero : Tendsto (fun n : ℕ ↦ c * ((2 : ℝ) ^ (-1 / μ)) ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)
  obtain ⟨n₂, hn₂⟩ :=
    eventually_atTop.mp (hzero.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨max 2 (max n₁ n₂), fun {Y} _ W _ {n} hn ↦ ?_⟩
  have h2_le : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1_le : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2_le : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have h2_pow : 2 * 1 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h2_le; omega
  have hmain := hn₁ W hn1_le (le_refl 1) h2_pow
  have hlog_pow : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Nat.cast_one, div_one, hlog_pow] at hmain
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast h2_le)
  have hc_pow : c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤ (ε / 2) * (2 : ℝ) ^ n * Real.logb 2 (n : ℝ) := by
    have hsplit : c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) =
        c * (((2 : ℝ) ^ (-1 / μ)) ^ n * (2 : ℝ) ^ n) := by
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / μ)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hsmall : c * ((2 : ℝ) ^ (-1 / μ)) ^ n ≤ ε / 2 := (hn₂ n hn2_le).le
    rw [hsplit, ← mul_assoc]
    calc (c * ((2 : ℝ) ^ (-1 / μ)) ^ n) * (2 : ℝ) ^ n
      _ ≤ (ε / 2) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ (ε / 2) * (2 : ℝ) ^ n * Real.logb 2 (n : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlog_ge1
  linarith

/-- **Consequence (iii): Semi-parallel sufficiency at $P = \lceil (2^n)^{1/\mu} \rceil$**:
setting $P = \lceil N^{1/\mu} \rceil$ achieves $\tilde{O}(N^{1 - 1/\mu})$ SSC latency, matching
the fully-parallel $N^{1 - 1/\mu}$ scaling up to an iterated logarithmic factor $\log_2 n$. -/
theorem sscTreeLatency_polarInfoSet_semiParallel_opt_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) :
    ∃ C > 0, ∀ {p_e : ℝ}, 0 < p_e → p_e < 1 → ∃ n₀ : ℕ,
      ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ}, n₀ ≤ n →
        let P := ⌈((2 : ℝ) ^ n) ^ (1 / μ)⌉₊
        (sscTreeLatency (polarInfoSet p_e W n) P : ℝ) ≤
          C * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * Real.logb 2 (n : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := sscTreeLatency_polarInfoSet_le hμ
  refine ⟨c + 3, by positivity, fun {p_e} hpe0 hpe1 ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hc hpe0 hpe1 zero_lt_one
  refine ⟨max 4 n₀, fun {Y} _ W _ {n} hn ↦ ?_⟩
  intro P
  have h4_le : 4 ≤ n := (le_max_left 4 n₀).trans hn
  have hn₀_le : n₀ ≤ n := (le_max_right 4 n₀).trans hn
  have hμ_pos : 0 < μ := hμ.pos
  have hμ2 : 2 < μ := hμ.two_lt
  have hP_pos : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hP_ge : ((2 : ℝ) ^ n) ^ (1 / μ) ≤ (P : ℝ) := Nat.le_ceil _
  have hP_lt : (P : ℝ) < ((2 : ℝ) ^ n) ^ (1 / μ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow_half : (4 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast h4_le]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / μ := by
      have : 1 / μ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hμ2
      linarith
    refine h1.trans ?_
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) (1 - 1 / μ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg n))
  have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 / μ) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have h2P : 2 * P ≤ 2 ^ n := by
    have hmul : 2 * (P : ℝ) ≤ (2 : ℝ) ^ n := by
      have hprod : ((2 : ℝ) ^ n) ^ (1 / μ) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) = (2 : ℝ) ^ n := by
        rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      nlinarith
    exact_mod_cast hmul
  have hmain := hn₀ W hn₀_le hP_pos h2P
  have hdiv_le : (2 : ℝ) ^ n / (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (P : ℝ))]
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * ((2 : ℝ) ^ n) ^ (1 / μ) := by
          rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      _ ≤ ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * (P : ℝ) :=
          mul_le_mul_of_nonneg_left hP_ge (by positivity)
  have hLL_le : Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) ≤ Real.logb 2 (n : ℝ) := by
    have hL_ge1 : 1 ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) := logb_two_div_ge_one hP_pos h2P
    have hL_le_n : Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) ≤ (n : ℝ) := by
      calc Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
          ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (div_le_self (by positivity) (by exact_mod_cast hP_pos))
        _ = (n : ℝ) := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hL_le_n
  have hLL_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
    logb_two_logb_two_div_nonneg hP_pos h2P
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ n))
  have hc_term : c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤
      c * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * Real.logb 2 (n : ℝ) :=
    le_mul_of_one_le_right (by positivity) hlogn_ge1
  have hsecond : (2 + 1) * ((2 : ℝ) ^ n / (P : ℝ)) *
        Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) ≤
      3 * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * Real.logb 2 (n : ℝ) := by
    have h1 := mul_le_mul hdiv_le hLL_le hLL_nn (by positivity)
    linarith
  linarith

/-- **Optimality of the semi-parallel threshold $N^{1/\mu}$**:
for any exponent $\alpha < 1 / \mu$ and constant $K : \mathbb{R}$, for all sufficiently large $n$
and all $1 \le P \le (2^n)^\alpha$, the semi-parallel latency term
$\frac{N}{P}\log_2\log_2\frac{N}{P}$ exceeds $K\,N^{1 - 1/\mu}$. -/
theorem semiParallel_lower_exponent_dominates {μ α K : ℝ}
    (hμ : IsScalingExponentUpperBound μ) (hα : α < 1 / μ) :
    ∃ n₀ : ℕ, ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ α →
      K * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤
        ((2 : ℝ) ^ n / (P : ℝ)) * Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  have hgap : 0 < 1 / μ - α := sub_pos.mpr hα
  have hlimK : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (1 / μ - α)) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt <|
      (Real.rpow_zero 2).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgap)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlimK.eventually_ge_atTop K)
  refine ⟨max n₁ 4, fun {n P} hn hP hP_le ↦ ?_⟩
  have hn1_le : n₁ ≤ n := (le_max_left n₁ 4).trans hn
  have hn4_le : 4 ≤ n := (le_max_right n₁ 4).trans hn
  have h1α_pos : 1 / 2 < 1 - α := by
    have : 1 / μ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hμ.two_lt
    linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hL_ge2 : (2 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) := by
    have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ n / (P : ℝ) := by
      have hdiv : (2 : ℝ) ^ ((1 - α) * (n : ℝ)) ≤ (2 : ℝ) ^ n / (P : ℝ) := by
        rw [le_div_iff₀ hP_pos]
        calc (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (P : ℝ)
          _ ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * ((2 : ℝ) ^ n) ^ α :=
              mul_le_mul_of_nonneg_left hP_le (by positivity)
          _ = (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]; congr 2; ring
          _ = (2 : ℝ) ^ n := by
              rw [← Real.rpow_add (by norm_num),
                show (1 - α) * (n : ℝ) + α * (n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
      refine le_trans ?_ hdiv
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4_le])
    calc (2 : ℝ) = Real.logb 2 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hpow2
  have hLL_ge1 : 1 ≤ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL_ge2
  have hK_le : K ≤ (2 : ℝ) ^ ((1 / μ - α) * (n : ℝ)) := by
    refine (hn₁ n hn1_le).trans_eq ?_
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity)]
  have hdiv_ge : K * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) ≤ (2 : ℝ) ^ n / (P : ℝ) := by
    rw [le_div_iff₀ hP_pos]
    calc K * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) * (P : ℝ)
      _ ≤ (2 : ℝ) ^ ((1 / μ - α) * (n : ℝ)) * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) *
            ((2 : ℝ) ^ n) ^ α :=
          mul_le_mul (mul_le_mul_of_nonneg_right hK_le (by positivity)) hP_le
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((1 / μ - α) * (n : ℝ)) * (2 : ℝ) ^ ((1 - 1 / μ) * (n : ℝ)) *
            (2 : ℝ) ^ (α * (n : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm (n : ℝ) (1 - 1 / μ), mul_comm (n : ℝ) α]
      _ = (2 : ℝ) ^ n := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            show (1 / μ - α) * (n : ℝ) + (1 - 1 / μ) * (n : ℝ) + α * (n : ℝ) = (n : ℝ) by ring,
            Real.rpow_natCast]
  exact hdiv_ge.trans (le_mul_of_one_le_right (by positivity) hLL_ge1)

/-! ### Part 5: Joint Non-Vacuity Witnesses on Concrete BMS Channels -/

private lemma bms_ninety_rate_latency {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y}
    [IsMarkovKernel W] (hW : IsBMSChannel W) :
    Filter.Tendsto (fun n ↦ polarCodeRate (1 / 1000) W n)
        Filter.atTop (nhds (channelInfoCapacity W)) ∧
      ∃ c > 0, ∃ n₀ : ℕ, ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
        (sscTreeLatency (polarInfoSet (1 / 1000) W n) P : ℝ) ≤
          c * ((2 : ℝ) ^ n) ^ (1 - 1 / (90 : ℝ)) + (2 + 1 / 10) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  obtain ⟨c, hc_pos, hc⟩ := IsBMSChannel.sscTreeLatency_polarInfoSet_le
    isScalingExponentUpperBound_ninety
  obtain ⟨n₀, hn₀⟩ := hc (p_e := 1 / 1000) (by norm_num) (by norm_num) (ε := 1 / 10) (by norm_num)
  obtain ⟨htend, hlat⟩ := hn₀ hW
  exact ⟨htend, c, hc_pos, n₀, hlat⟩

/-- Joint non-vacuity witness on $\mathrm{BEC}(1/2)$ with $\mu = 90$, $p_e = 1/1000$, and
$\varepsilon = 1/10$: `binaryErasureChannel (1 / 2)` is a non-degenerate BMS channel of capacity
$1/2$ whose polar codes converge in rate to $1/2$ and satisfy Theorem 1. -/
theorem nonvacuity_bec_half_ssc_theorem1 :
    let W := binaryErasureChannel (1 / 2) (by norm_num) (by norm_num)
    IsBMSChannel W ∧ channelInfoCapacity W = 1 / 2 ∧
      bhattacharyyaParam W = 1 / 2 ∧
      Filter.Tendsto (fun n ↦ polarCodeRate (1 / 1000) W n) Filter.atTop (nhds (1 / 2)) ∧
      ∃ c > 0, ∃ n₀ : ℕ, ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
        (sscTreeLatency (polarInfoSet (1 / 1000) W n) P : ℝ) ≤
          c * ((2 : ℝ) ^ n) ^ (1 - 1 / (90 : ℝ)) + (2 + 1 / 10) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  intro W
  have hBMS : IsBMSChannel W :=
    isBMSChannel_binaryErasureChannel (1 / 2) (by norm_num) (by norm_num)
  have hcap : channelInfoCapacity W = 1 / 2 := by
    rw [channelInfoCapacity_binaryErasureChannel]; norm_num
  have hZ : bhattacharyyaParam W = 1 / 2 :=
    bhattacharyyaParam_binaryErasureChannel (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨htend, hlat⟩ := bms_ninety_rate_latency hBMS
  rw [hcap] at htend
  exact ⟨hBMS, hcap, hZ, htend, hlat⟩

/-- Joint non-vacuity witness on $\mathrm{BSC}(1/8)$ with $\mu = 90$, $p_e = 1/1000$, and
$\varepsilon = 1/10$: `discreteChannelToKernel (binarySymmetricChannel (1 / 8))` is a
non-degenerate BMS channel whose polar codes converge in rate to `channelInfoCapacity W` and
satisfy Theorem 1. -/
theorem nonvacuity_bsc_eighth_ssc_theorem1 :
    let W := discreteChannelToKernel (binarySymmetricChannel (1 / 8) (by norm_num) (by norm_num))
    IsBMSChannel W ∧ channelInfoCapacity W = 1 - Real.qaryEntropyBase 2 (1 / 8) ∧
      bhattacharyyaParam W = 2 * Real.sqrt (7 / 64) ∧
      Filter.Tendsto (fun n ↦ polarCodeRate (1 / 1000) W n)
        Filter.atTop (nhds (channelInfoCapacity W)) ∧
      ∃ c > 0, ∃ n₀ : ℕ, ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
        (sscTreeLatency (polarInfoSet (1 / 1000) W n) P : ℝ) ≤
          c * ((2 : ℝ) ^ n) ^ (1 - 1 / (90 : ℝ)) + (2 + 1 / 10) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  intro W
  have hBMS : IsBMSChannel W :=
    isBMSChannel_discreteChannelToKernel_binarySymmetricChannel (1 / 8) (by norm_num) (by norm_num)
  have hcap : channelInfoCapacity W = 1 - Real.qaryEntropyBase 2 (1 / 8) :=
    channelInfoCapacity_discreteChannelToKernel_binarySymmetricChannel (1 / 8) (by norm_num)
      (by norm_num)
  have hZ : bhattacharyyaParam W = 2 * Real.sqrt (7 / 64) := by
    rw [bhattacharyyaParam_discreteChannelToKernel_binarySymmetricChannel]; norm_num
  exact ⟨hBMS, hcap, hZ, bms_ninety_rate_latency hBMS⟩

/-- Continuous-alphabet joint non-vacuity witness on $\mathrm{BAWGNC}(1)$ (`binaryAWGNC 1 :
Kernel Bool ℝ`) with $\mu = 90$, $p_e = 1/1000$, and $\varepsilon = 1/10$: `binaryAWGNC 1` is a
non-degenerate continuous BMS channel with $0 < C(W) < 1$ and $Z(W) = e^{-1/2}$ whose polar codes
converge in rate to `channelInfoCapacity W` and satisfy Theorem 1. -/
theorem nonvacuity_bawgnc_one_ssc_theorem1 :
    let W := binaryAWGNC 1
    IsBMSChannel W ∧ 0 < channelInfoCapacity W ∧ channelInfoCapacity W < 1 ∧
      bhattacharyyaParam W = Real.exp (-1 / 2) ∧
      Filter.Tendsto (fun n ↦ polarCodeRate (1 / 1000) W n)
        Filter.atTop (nhds (channelInfoCapacity W)) ∧
      ∃ c > 0, ∃ n₀ : ℕ, ∀ ⦃n P : ℕ⦄, n₀ ≤ n → 1 ≤ P → 2 * P ≤ 2 ^ n →
        (sscTreeLatency (polarInfoSet (1 / 1000) W n) P : ℝ) ≤
          c * ((2 : ℝ) ^ n) ^ (1 - 1 / (90 : ℝ)) + (2 + 1 / 10) * ((2 : ℝ) ^ n / (P : ℝ)) *
            Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) := by
  intro W
  have hBMS : IsBMSChannel W := isBMSChannel_binaryAWGNC 1
  have hcap_eq : symmetricCapacity W = channelInfoCapacity W :=
    symmetricCapacity_binaryAWGNC_eq_channelInfoCapacity 1
  have hcap_pos : 0 < channelInfoCapacity W := by
    rw [← hcap_eq]; exact symmetricCapacity_binaryAWGNC_pos one_ne_zero
  have hcap_lt : channelInfoCapacity W < 1 := by
    rw [← hcap_eq]; exact symmetricCapacity_binaryAWGNC_lt_one one_ne_zero
  have hZ : bhattacharyyaParam W = Real.exp (-1 / 2) := by
    rw [bhattacharyyaParam_binaryAWGNC one_ne_zero]; norm_num
  exact ⟨hBMS, hcap_pos, hcap_lt, hZ, bms_ninety_rate_latency hBMS⟩

end

end Papers.arxiv_2012_13378

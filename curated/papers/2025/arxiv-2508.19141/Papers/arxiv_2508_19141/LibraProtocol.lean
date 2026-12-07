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

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2508_19141.BestResponse
public import Papers.arxiv_2508_19141.Defs
public import Papers.arxiv_2508_19141.EqualValueTable
public import Papers.arxiv_2508_19141.PotentialAndEquilibria

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): LIBRA Protocol and Jain Fairness

Formalization of Section IV (`sec:libra`), Algorithm 1 (`alg:ibr`), and Section VI (`eq:jfi`,
energy metric) of Chiariotti and Zanella under standard Lean axioms (building on the equal-value
and Table I analysis in `Papers.arxiv_2508_19141.EqualValueTable`).

## Main declarations

- **cDNS Equilibrium Analysis (`CDNSAnalysis`)**: exact expected reward of `cdnsStrategy k`
  (`expectedReward_cdnsStrategy`), constrained pure Nash equilibrium at zero cost `ψ = 0`
  (`isNashEquilibriumOn_cdnsStrategy_zero`), and instability of `cdnsStrategy k` when `0 < ψ`
  and `k` places positive probability below `ψ` (`not_isNashEquilibriumOn_cdnsStrategy_of_pos`).
- **LIBRA Iterative Best-Response Algorithm (`LibraAlgorithm`)**: discrete grid best-response
  projection (`libraNodeUpdate`), sequential round sweep (`libraRound`), iteration sequence
  (`libraIterate`), equal-value initialization (`libraEqualValueInit`,
  `libraEqualValueInit_mem_pi`), initialized Algorithm 1 trajectory (`libraAlgorithmRun`,
  `libraAlgorithmRun_mem_pi`), monotone reward improvement
  (`thresholdExpectedReward_le_libraRound`), finite convergence (`exists_libraRound_fixedPoint`),
  constrained pure Nash equilibrium optimality of fixed points
  (`libraRound_fixedPoint_isNashEquilibriumOn`), and end-to-end Algorithm 1 convergence from the
  equal-value initialization (`exists_libraAlgorithm_fixedPoint_isNashEquilibriumOn`).
- **Energy Metric & Jain Fairness Index (`EnergyAndFairness`)**: aggregate transmission rate
  `totalTxRate` ($E = \sum_n \bar{x}_n$) and Jain Fairness Index `jainFairnessIndex` with bounds
  `[0, 1]`, unit fairness under equal rates, and `1 / N` fairness under cDNS.

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section IV (`sec:libra`),
  Algorithm 1 (`alg:ibr`), and Section VI (`sec:results`), Equation (21) (`eq:jfi`).

## Formalization Notes

- In Algorithm 1 (`alg:ibr`, `paper.tex`, line 477), pseudocode line
  2 sets $\boldsymbol{\theta}^{(1)} \gets \mathbf{0}, i \gets 1$ before checking
  $\boldsymbol{\theta}^{(i)} \neq \boldsymbol{\theta}^{(i-1)}$ (then overwrites
  $\boldsymbol{\theta}^{(1)}$ inside the loop and returns $\boldsymbol{\theta}^{(i)}$ after
  incrementing $i$), rather than testing the fixed-point condition
  $\boldsymbol{\theta}^{(i+1)} = \boldsymbol{\theta}^{(i)}$ directly (if
  $\boldsymbol{\theta}^{(0)} = \mathbf{0}$, the literal sentinel exits before any best-response
  sweep). `libraAlgorithmRun` iterates `libraRound` from `libraEqualValueInit` until
  $\boldsymbol{\theta}^{(k+1)} = \boldsymbol{\theta}^{(k)}$
  (`exists_libraAlgorithm_fixedPoint_isNashEquilibriumOn`).
-/

public section

namespace Papers.arxiv_2508_19141

open scoped BigOperators

section CDNSAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma expectedTxProb_cdnsStrategy_self (V : Finset ℝ) (p : ι → ℝ → ℝ) (k : ι)
    (hp_sum : ∑ v ∈ V, p k v = 1) :
    expectedTxProb V (p k) (cdnsStrategy k k) = 1 := by
  rw [expectedTxProb_def]; simp only [cdnsStrategy_self, mul_one, hp_sum]

omit [Fintype ι] in
private lemma expectedTxProb_cdnsStrategy_of_ne (V : Finset ℝ) (p : ι → ℝ → ℝ) {k m : ι}
    (hmk : m ≠ k) :
    expectedTxProb V (p m) (cdnsStrategy k m) = 0 := by
  rw [expectedTxProb_def]; simp only [cdnsStrategy_of_ne hmk, mul_zero, Finset.sum_const_zero]

private lemma otherSilenceProb_cdnsStrategy_self (V : Finset ℝ) (p : ι → ℝ → ℝ) (k : ι) :
    otherSilenceProb V p (cdnsStrategy k) k = 1 := by
  rw [otherSilenceProb_def]
  refine Finset.prod_eq_one fun l hl ↦ ?_
  rw [expectedTxProb_cdnsStrategy_of_ne V p (Finset.ne_of_mem_erase hl), sub_zero]

private lemma otherSilenceProb_cdnsStrategy_of_ne (V : Finset ℝ) (p : ι → ℝ → ℝ) {k n : ι}
    (hnk : n ≠ k) (hp_sum : ∑ v ∈ V, p k v = 1) :
    otherSilenceProb V p (cdnsStrategy k) n = 0 := by
  rw [otherSilenceProb_def]
  have hk_mem : k ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnk.symm, Finset.mem_univ k⟩
  refine Finset.prod_eq_zero hk_mem ?_
  rw [expectedTxProb_cdnsStrategy_self V p k hp_sum, sub_self]

private lemma sum_other_cdns_eq_zero (V : Finset ℝ) (p : ι → ℝ → ℝ) (k : ι) :
    ∑ m ∈ Finset.univ.erase k,
      ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase k,
        (1 - expectedTxProb V (p l) (cdnsStrategy k l))) * p m u * cdnsStrategy k m u = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  simp [cdnsStrategy_of_ne (Finset.ne_of_mem_erase hm)]

/-- Expected push-based GoMA reward under the canonical Dominant Node Strategy `cdnsStrategy k`
equals $\sum_{v \in V} v p_{k,v} - \psi$. -/
theorem expectedReward_cdnsStrategy (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) (k : ι)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    expectedReward V p ψ (cdnsStrategy k) = (∑ v ∈ V, v * p k v) - ψ := by
  rw [expectedReward_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have h_other_rew :
      ∑ n ∈ Finset.univ.erase k,
        ∑ v ∈ V, v * otherSilenceProb V p (cdnsStrategy k) n * p n v * cdnsStrategy k n v = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp [cdnsStrategy_of_ne (Finset.ne_of_mem_erase hn)]
  have h_other_tx : ∑ n ∈ Finset.univ.erase k, expectedTxProb V (p n) (cdnsStrategy k n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ expectedTxProb_cdnsStrategy_of_ne V p (Finset.ne_of_mem_erase hn)
  rw [h_other_rew, h_other_tx, add_zero, add_zero,
    otherSilenceProb_cdnsStrategy_self, expectedTxProb_cdnsStrategy_self V p k (hp_sum k)]
  simp [mul_one]

/-- When the transmission cost is zero ($\psi = 0$) and VoI values are nonnegative, every
canonical Dominant Node Strategy `cdnsStrategy k` is a constrained pure Nash equilibrium on
`strategyBox ι V`. -/
theorem isNashEquilibriumOn_cdnsStrategy_zero (V : Finset ℝ) (p : ι → ℝ → ℝ) (k : ι)
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    GameTheory.IsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p 0) (cdnsStrategy k) := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ cdnsStrategy_mem_strategyBox V k i, fun i f hf ↦ ?_⟩
  simp only [gomaUtility_apply]
  rw [expectedReward_cdnsStrategy V p 0 k hp_sum, sub_zero]
  by_cases hik : i = k
  · subst hik
    rw [expectedReward_update_eq, otherSilenceProb_cdnsStrategy_self, sum_other_cdns_eq_zero]
    simp only [zero_mul, sub_zero, zero_add, mul_one]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    calc
      v * p i v * f v ≤ v * p i v * 1 :=
        mul_le_mul_of_nonneg_left (hf v hv).2 (mul_nonneg (hV v hv) (hp_nonneg i v hv))
      _ = v * p i v := mul_one _
  · rw [expectedReward_update_eq, otherSilenceProb_cdnsStrategy_of_ne V p hik (hp_sum k)]
    have hk_mem : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    have hA_eq :
        (∑ m ∈ Finset.univ.erase i,
          ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase i,
            (1 - expectedTxProb V (p l) (cdnsStrategy k l))) * p m u * cdnsStrategy k m u) =
          ∑ u ∈ V, u * p k u := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hk_mem]
      have h_rest :
          ∑ m ∈ (Finset.univ.erase i).erase k,
            ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase i,
              (1 - expectedTxProb V (p l) (cdnsStrategy k l))) *
              p m u * cdnsStrategy k m u = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun u _ ↦ ?_
        simp [cdnsStrategy_of_ne (Finset.ne_of_mem_erase hm)]
      have h_prod :
          (∏ l ∈ (Finset.univ.erase k).erase i,
            (1 - expectedTxProb V (p l) (cdnsStrategy k l))) = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [expectedTxProb_cdnsStrategy_of_ne V p hlk, sub_zero]
      rw [h_rest, add_zero, h_prod]
      simp [mul_one]
    rw [hA_eq]
    simp only [mul_zero, zero_sub, zero_mul, sub_zero]
    have hA_nonneg : 0 ≤ ∑ u ∈ V, u * p k u :=
      Finset.sum_nonneg fun u hu ↦ mul_nonneg (hV u hu) (hp_nonneg k u hu)
    have h_tail : ∑ v ∈ V, (-(∑ u ∈ V, u * p k u)) * p i v * f v ≤ 0 :=
      Finset.sum_nonpos fun v hv ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA_nonneg) (hp_nonneg i v hv)) (hf v hv).1
    linarith

/-- Whenever `0 < ψ` and the dominant node `k` assigns positive probability to at least one
value strictly below `ψ`, `cdnsStrategy k` is not a constrained Nash equilibrium: node `k`
strictly improves its reward by deviating to `thresholdStrategy ψ`. -/
theorem not_isNashEquilibriumOn_cdnsStrategy_of_pos {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {ψ : ℝ} {k : ι} (hψ : 0 < ψ) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hex : ∃ v ∈ V, v < ψ ∧ 0 < p k v) :
    ¬ GameTheory.IsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ) (cdnsStrategy k) := by
  intro hne
  obtain ⟨v₀, hv₀V, hv₀ψ, hp₀⟩ := hex
  have hdev := hne.le (i := k) (y := thresholdStrategy ψ) (thresholdStrategy_mem_strategyBox V k ψ)
  simp only [gomaUtility_apply] at hdev
  rw [expectedReward_cdnsStrategy V p ψ k hp_sum, expectedReward_update_eq,
    otherSilenceProb_cdnsStrategy_self, sum_other_cdns_eq_zero] at hdev
  have htx0 : ∑ m ∈ Finset.univ.erase k, expectedTxProb V (p m) (cdnsStrategy k m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ expectedTxProb_cdnsStrategy_of_ne V p (Finset.ne_of_mem_erase hm)
  rw [htx0] at hdev
  simp only [mul_zero, sub_zero, zero_add, mul_one] at hdev
  have h_cdns_sum : (∑ v ∈ V, v * p k v) - ψ = ∑ v ∈ V, (v - ψ) * p k v := by
    calc
      (∑ v ∈ V, v * p k v) - ψ = (∑ v ∈ V, v * p k v) - ψ * ∑ v ∈ V, p k v := by
        rw [hp_sum k, mul_one]
      _ = ∑ v ∈ V, (v - ψ) * p k v := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h_cdns_sum] at hdev
  have hpos_sum : 0 < ∑ v ∈ V, (ψ - v) * p k v * (1 - thresholdStrategy ψ v) := by
    refine Finset.sum_pos' (fun v hv ↦ ?_) ⟨v₀, hv₀V, ?_⟩
    · by_cases hvψ : ψ < v
      · rw [thresholdStrategy_of_lt hvψ]; simp
      · have hvle : v ≤ ψ := not_lt.mp hvψ
        rw [thresholdStrategy_of_le hvle]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hvle) (hp_nonneg k v hv)) (by norm_num)
    · rw [thresholdStrategy_of_le hv₀ψ.le, sub_zero, mul_one]
      rcases le_or_gt v₀ 0 with hv₀_le | hv₀_pos
      · have h1 : 0 < ψ * p k v₀ := mul_pos hψ hp₀
        have h2 : v₀ * p k v₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv₀_le hp₀.le
        linarith
      · exact mul_pos (sub_pos.mpr hv₀ψ) hp₀
  have h_diff_eq :
      (∑ v ∈ V, (v - ψ) * p k v * thresholdStrategy ψ v) - (∑ v ∈ V, (v - ψ) * p k v) =
        ∑ v ∈ V, (ψ - v) * p k v * (1 - thresholdStrategy ψ v) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

end CDNSAnalysis

section LibraAlgorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-node discrete best-response projection onto `V` used in Algorithm 1 (`alg:ibr`):
returns $\max \{v \in V \mid v \le \theta_n^*(\boldsymbol{\theta}_{-n})\}$ when
$\zeta_n(\boldsymbol{\theta}) > 0$ (and the filter is nonempty), and $\max V$ otherwise. -/
noncomputable def libraNodeUpdate (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) : ℝ := by
  classical
  exact if 0 < otherSilenceProb V p (thresholdProfile θ) n then
    let S : Finset ℝ := V.filter (fun v ↦ v ≤ thresholdBestResponse V p ψ θ n)
    if hS : S.Nonempty then S.max' hS else V.max' ⟨0, h0V⟩
  else V.max' ⟨0, h0V⟩

/-- Definitional equation for `libraNodeUpdate`. -/
theorem libraNodeUpdate_def (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) :
    libraNodeUpdate V h0V p ψ θ n = by
  classical
  exact if 0 < otherSilenceProb V p (thresholdProfile θ) n then
    let S : Finset ℝ := V.filter (fun v ↦ v ≤ thresholdBestResponse V p ψ θ n)
    if hS : S.Nonempty then S.max' hS else V.max' ⟨0, h0V⟩
  else V.max' ⟨0, h0V⟩ := by
  unfold libraNodeUpdate; rfl

/-- Every `libraNodeUpdate` lies in `V`. -/
theorem libraNodeUpdate_mem (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) : libraNodeUpdate V h0V p ψ θ n ∈ V := by
  classical
  rw [libraNodeUpdate_def]
  by_cases hζ : 0 < otherSilenceProb V p (thresholdProfile θ) n
  · simp only [hζ, ↓reduceIte]
    split_ifs with hS
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ hS)).1
    · exact Finset.max'_mem V ⟨0, h0V⟩
  · simp [hζ, Finset.max'_mem V ⟨0, h0V⟩]

private lemma thresholdStrategy_libraNodeUpdate_eq {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ} {θ : ι → ℝ} {n : ι}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ)
    (hζ : 0 < otherSilenceProb V p (thresholdProfile θ) n) {v : ℝ} (hv : v ∈ V) :
    thresholdStrategy (libraNodeUpdate V h0V p ψ θ n) v =
      thresholdStrategy (bestResponseThreshold V p ψ (thresholdProfile θ) n) v := by
  classical
  have hθ_nonneg : 0 ≤ thresholdBestResponse V p ψ θ n := by
    rw [← bestResponseThreshold_thresholdProfile_eq]
    exact bestResponseThreshold_nonneg hV hp_nonneg hp_sum
      (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) hψ hζ
  let S := V.filter (fun u ↦ u ≤ thresholdBestResponse V p ψ θ n)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0V, hθ_nonneg⟩⟩
  have h_upd : libraNodeUpdate V h0V p ψ θ n = S.max' hS := by
    rw [libraNodeUpdate_def]; simp only [hζ, ↓reduceIte]
    exact dite_eq_left_of_eq_true (eq_true hS)
  have hmax_le : S.max' hS ≤ thresholdBestResponse V p ψ θ n :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  rw [h_upd, bestResponseThreshold_thresholdProfile_eq]
  have hiff : v ≤ thresholdBestResponse V p ψ θ n ↔ v ≤ S.max' hS :=
    ⟨fun h ↦ Finset.le_max' S v (Finset.mem_filter.mpr ⟨hv, h⟩), fun h ↦ h.trans hmax_le⟩
  by_cases hvθ : v ≤ thresholdBestResponse V p ψ θ n
  · rw [thresholdStrategy_of_le hvθ, thresholdStrategy_of_le (hiff.mp hvθ)]
  · have hlt1 : thresholdBestResponse V p ψ θ n < v := not_le.mp hvθ
    rw [thresholdStrategy_of_lt hlt1, thresholdStrategy_of_lt (hmax_le.trans_lt hlt1)]

private lemma thresholdStrategy_libraNodeUpdate_of_eq_br {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ} {θ : ι → ℝ} {n : ι}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ)
    (hζ : 0 < otherSilenceProb V p (thresholdProfile θ) n) {v : ℝ} (hv : v ∈ V)
    (hv_eq : v = bestResponseThreshold V p ψ (thresholdProfile θ) n) :
    thresholdStrategy (libraNodeUpdate V h0V p ψ θ n) v = 0 := by
  rw [thresholdStrategy_libraNodeUpdate_eq h0V hV hp_nonneg hp_sum hψ hζ hv, hv_eq]
  exact thresholdStrategy_of_le le_rfl

/-- The threshold policy induced by `libraNodeUpdate` is a constrained best response on
`strategyBox ι V` against `thresholdProfile θ`. -/
theorem isBestResponseOn_thresholdStrategy_libraNodeUpdate {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ} {θ : ι → ℝ} {n : ι}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) :
    GameTheory.IsBestResponseOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y) n
      (thresholdProfile θ) (thresholdStrategy (libraNodeUpdate V h0V p ψ θ n)) := by
  have hζ_nonneg : 0 ≤ otherSilenceProb V p (thresholdProfile θ) n :=
    otherSilenceProb_nonneg hp_nonneg hp_sum
      (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) n
  rcases lt_or_eq_of_le hζ_nonneg with hζ_pos | hζ_zero
  · have hbr0 := isBestResponseOn_thresholdStrategy_bestResponseThreshold ψ (hp_nonneg n) hζ_pos
    refine ⟨thresholdStrategy_mem_strategyBox V n _, fun g hg ↦ ?_⟩
    dsimp only
    rw [expectedReward_update_indiff_at_threshold V p ψ (thresholdProfile θ) n hζ_pos.ne'
      fun v hv _ ↦ thresholdStrategy_libraNodeUpdate_eq h0V hV hp_nonneg hp_sum hψ hζ_pos hv]
    exact hbr0.le hg
  · have h_upd : libraNodeUpdate V h0V p ψ θ n = V.max' ⟨0, h0V⟩ := by
      rw [libraNodeUpdate_def]; simp [← hζ_zero]
    rw [h_upd]
    exact isBestResponseOn_of_otherSilenceProb_eq_zero hV hp_nonneg hp_sum
      (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) hψ hζ_zero.symm
      (fun v hv ↦ Finset.le_max' V v hv)

/-- One full LIBRA sweep (Algorithm 1 inner loop) updating nodes sequentially along `order`. -/
noncomputable def libraRound (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (θ : ι → ℝ) : ι → ℝ :=
  order.foldl (fun cur n ↦ Function.update cur n (libraNodeUpdate V h0V p ψ cur n)) θ

/-- Definitional equation for `libraRound`. -/
theorem libraRound_def (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (θ : ι → ℝ) :
    libraRound V h0V p ψ order θ =
      order.foldl (fun cur n ↦ Function.update cur n (libraNodeUpdate V h0V p ψ cur n)) θ := by
  unfold libraRound; rfl

/-- `libraRound` preserves membership in the discrete threshold grid $V^{\mathcal{N}}$. -/
theorem libraRound_mem_pi (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) {θ : ι → ℝ} (hθ : θ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ))) :
    libraRound V h0V p ψ order θ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)) := by
  rw [libraRound_def]
  induction order generalizing θ with
  | nil => exact hθ
  | cons n rest ih =>
    simp only [List.foldl_cons]
    refine ih fun m _ ↦ ?_
    by_cases hmn : m = n
    · subst hmn; rw [Function.update_self]; exact libraNodeUpdate_mem V h0V p ψ θ m
    · rw [Function.update_of_ne hmn]; exact hθ m trivial

/-- Multi-round LIBRA iteration sequence $\boldsymbol{\theta}^{(k)}$ starting from
$\boldsymbol{\theta}^{(0)}$. -/
noncomputable def libraIterate (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (θ₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => θ₀
  | k + 1 => libraRound V h0V p ψ order (libraIterate V h0V p ψ order θ₀ k)

/-- Zeroth iterate of `libraIterate`. -/
@[simp]
theorem libraIterate_zero (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (θ₀ : ι → ℝ) :
    libraIterate V h0V p ψ order θ₀ 0 = θ₀ := by
  unfold libraIterate; rfl

/-- Successor step of `libraIterate`. -/
@[simp]
theorem libraIterate_succ (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (θ₀ : ι → ℝ) (k : ℕ) :
    libraIterate V h0V p ψ order θ₀ (k + 1) =
      libraRound V h0V p ψ order (libraIterate V h0V p ψ order θ₀ k) := by
  rw [libraIterate.eq_2]

/-- Every iterate of `libraIterate` remains in the discrete threshold grid $V^{\mathcal{N}}$. -/
theorem libraIterate_mem_pi (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) {θ₀ : ι → ℝ}
    (hθ₀ : θ₀ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ))) (k : ℕ) :
    libraIterate V h0V p ψ order θ₀ k ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)) := by
  induction k with
  | zero => exact hθ₀
  | succ k ih => exact libraRound_mem_pi V h0V p ψ order ih

omit [Fintype ι] in
private lemma thresholdProfile_update (θ : ι → ℝ) (n : ι) (val : ℝ) :
    thresholdProfile (Function.update θ n val) =
      Function.update (thresholdProfile θ) n (thresholdStrategy val) := by
  funext m; by_cases hmn : m = n
  · subst hmn; simp [thresholdProfile_def]
  · simp [thresholdProfile_def, hmn]

omit [Fintype ι] in
private lemma thresholdProfile_update_self (θ : ι → ℝ) (n : ι) :
    Function.update (thresholdProfile θ) n (thresholdStrategy (θ n)) = thresholdProfile θ := by
  funext m; by_cases hmn : m = n
  · subst hmn; simp [thresholdProfile_def]
  · simp [thresholdProfile_def, hmn]

private lemma foldl_update_eq_of_notMem (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ)
    (ψ : ℝ) (L : List ι) (φ : ι → ℝ) {n : ι} (hn : n ∉ L) :
    L.foldl (fun cur m ↦ Function.update cur m (libraNodeUpdate V h0V p ψ cur m)) φ n = φ n := by
  induction L generalizing φ with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun h ↦ hn (List.mem_cons.mpr (Or.inr h))),
      Function.update_of_ne (fun h ↦ hn (List.mem_cons.mpr (Or.inl h)))]

private lemma thresholdExpectedReward_le_nodeUpdate {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (θ : ι → ℝ) (n : ι) :
    thresholdExpectedReward V p ψ θ ≤
      thresholdExpectedReward V p ψ (Function.update θ n (libraNodeUpdate V h0V p ψ θ n)) := by
  rw [thresholdExpectedReward_def, thresholdExpectedReward_def, thresholdProfile_update]
  have hbr := isBestResponseOn_thresholdStrategy_libraNodeUpdate h0V (p := p) (ψ := ψ)
    (θ := θ) (n := n) hV hp_nonneg hp_sum hψ
  have hle := hbr.le (thresholdStrategy_mem_strategyBox V n (θ n))
  rw [thresholdProfile_update_self] at hle; exact hle

/-- **Monotone reward improvement**: each LIBRA round never decreases `thresholdExpectedReward`. -/
theorem thresholdExpectedReward_le_libraRound {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι) (θ : ι → ℝ) :
    thresholdExpectedReward V p ψ θ ≤
      thresholdExpectedReward V p ψ (libraRound V h0V p ψ order θ) := by
  rw [libraRound_def]
  induction order generalizing θ with
  | nil => exact le_rfl
  | cons n rest ih =>
    simp only [List.foldl_cons]
    exact (thresholdExpectedReward_le_nodeUpdate h0V hV hp_nonneg hp_sum hψ θ n).trans (ih _)

private noncomputable def totalThresholdTxProb (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ n : ι, expectedTxProb V (p n) (thresholdStrategy (θ n))

private lemma nodeUpdate_tx_le_and_pw_of_eq {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) {θ : ι → ℝ} {n : ι}
    (hrew : thresholdExpectedReward V p ψ
      (Function.update θ n (libraNodeUpdate V h0V p ψ θ n)) =
      thresholdExpectedReward V p ψ θ) :
    totalThresholdTxProb V p (Function.update θ n (libraNodeUpdate V h0V p ψ θ n)) ≤
      totalThresholdTxProb V p θ ∧
    (totalThresholdTxProb V p (Function.update θ n (libraNodeUpdate V h0V p ψ θ n)) =
      totalThresholdTxProb V p θ →
      ∀ (m : ι) (v : ℝ), v ∈ V →
        p m v * thresholdStrategy (Function.update θ n (libraNodeUpdate V h0V p ψ θ n) m) v =
          p m v * thresholdStrategy (θ m) v) := by
  let θ' := libraNodeUpdate V h0V p ψ θ n
  have h_tx_split : ∀ φ : ι → ℝ,
      totalThresholdTxProb V p φ =
        expectedTxProb V (p n) (thresholdStrategy (φ n)) +
          ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (thresholdStrategy (φ m)) :=
    fun φ ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)).symm
  have h_other_eq :
      ∑ m ∈ Finset.univ.erase n,
        expectedTxProb V (p m) (thresholdStrategy (Function.update θ n θ' m)) =
      ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (thresholdStrategy (θ m)) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have h_le_pw : ∀ v ∈ V, p n v * thresholdStrategy θ' v ≤ p n v * thresholdStrategy (θ n) v := by
    have hζ_nonneg : 0 ≤ otherSilenceProb V p (thresholdProfile θ) n :=
      otherSilenceProb_nonneg hp_nonneg hp_sum
        (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) n
    rcases lt_or_eq_of_le hζ_nonneg with hζ_pos | hζ_zero
    · have h_sub := expectedReward_update_sub_eq V p ψ (thresholdProfile θ) n
        (thresholdStrategy θ') (thresholdStrategy (θ n)) hζ_pos.ne'
      rw [← thresholdProfile_update, thresholdProfile_update_self,
        ← thresholdExpectedReward_def, ← thresholdExpectedReward_def, hrew, sub_self] at h_sub
      have h_term_nn : ∀ v ∈ V,
          0 ≤ otherSilenceProb V p (thresholdProfile θ) n *
            (v - bestResponseThreshold V p ψ (thresholdProfile θ) n) *
            p n v * (thresholdStrategy θ' v - thresholdStrategy (θ n) v) := by
        intro v hv
        set θ_star := bestResponseThreshold V p ψ (thresholdProfile θ) n
        rw [thresholdStrategy_libraNodeUpdate_eq h0V hV hp_nonneg hp_sum hψ hζ_pos hv]
        have hsign :
            0 ≤ (v - θ_star) * (thresholdStrategy θ_star v - thresholdStrategy (θ n) v) := by
          by_cases hvθ : θ_star < v
          · rw [thresholdStrategy_of_lt hvθ]
            exact mul_nonneg (sub_nonneg.mpr hvθ.le)
              (sub_nonneg.mpr (thresholdStrategy_mem_strategyBox V n (θ n) v hv).2)
          · have hvle : v ≤ θ_star := not_lt.mp hvθ
            rw [thresholdStrategy_of_le hvle]
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hvle)
              (sub_nonpos.mpr (thresholdStrategy_mem_strategyBox V n (θ n) v hv).1)
        calc
          0 ≤ otherSilenceProb V p (thresholdProfile θ) n * p n v *
                ((v - θ_star) * (thresholdStrategy θ_star v - thresholdStrategy (θ n) v)) :=
            mul_nonneg (mul_nonneg hζ_pos.le (hp_nonneg n v hv)) hsign
          _ = otherSilenceProb V p (thresholdProfile θ) n * (v - θ_star) *
                p n v * (thresholdStrategy θ_star v - thresholdStrategy (θ n) v) := by ring
      have h_term0 := (Finset.sum_eq_zero_iff_of_nonneg h_term_nn).mp h_sub.symm
      intro v hv
      by_cases hv_eq : v = bestResponseThreshold V p ψ (thresholdProfile θ) n
      · rw [thresholdStrategy_libraNodeUpdate_of_eq_br h0V hV hp_nonneg hp_sum hψ hζ_pos hv hv_eq,
          mul_zero]
        exact mul_nonneg (hp_nonneg n v hv) (thresholdStrategy_mem_strategyBox V n (θ n) v hv).1
      · have ht := h_term0 v hv
        have h_fac_ne :
            otherSilenceProb V p (thresholdProfile θ) n *
              (v - bestResponseThreshold V p ψ (thresholdProfile θ) n) ≠ 0 :=
          mul_ne_zero hζ_pos.ne' (sub_ne_zero.mpr hv_eq)
        rw [mul_assoc] at ht
        have ht2 := (mul_eq_zero.mp ht).resolve_left h_fac_ne
        exact le_of_eq (by linarith)
    · have h_upd : θ' = V.max' ⟨0, h0V⟩ := by
        dsimp [θ']; rw [libraNodeUpdate_def]; simp [← hζ_zero]
      intro v hv
      rw [h_upd, thresholdStrategy_of_le (Finset.le_max' V v hv), mul_zero]
      exact mul_nonneg (hp_nonneg n v hv) (thresholdStrategy_mem_strategyBox V n (θ n) v hv).1
  have h_tx_le :
      totalThresholdTxProb V p (Function.update θ n θ') ≤ totalThresholdTxProb V p θ := by
    rw [h_tx_split (Function.update θ n θ'), h_tx_split θ, Function.update_self, h_other_eq]
    have h_sum_le : expectedTxProb V (p n) (thresholdStrategy θ') ≤
        expectedTxProb V (p n) (thresholdStrategy (θ n)) := Finset.sum_le_sum h_le_pw
    linarith
  refine ⟨h_tx_le, fun htx m v hv ↦ ?_⟩
  by_cases hmn : m = n
  · subst hmn; simp only [Function.update_self]
    have htx_node : expectedTxProb V (p m) (thresholdStrategy θ') =
        expectedTxProb V (p m) (thresholdStrategy (θ m)) := by
      rw [h_tx_split (Function.update θ m θ'), h_tx_split θ, Function.update_self, h_other_eq]
        at htx
      linarith
    have h_sum0 :
        ∑ u ∈ V, (p m u * thresholdStrategy (θ m) u - p m u * thresholdStrategy θ' u) = 0 := by
      rw [Finset.sum_sub_distrib, ← expectedTxProb_def, ← expectedTxProb_def, htx_node, sub_self]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun u hu ↦ sub_nonneg.mpr (h_le_pw u hu))).mp h_sum0 v hv)).symm
  · simp only [Function.update_of_ne hmn]

private lemma libraNodeUpdate_congr_of_pw {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ)
    (ψ : ℝ) {θ₁ θ₂ : ι → ℝ}
    (hpw : ∀ (m : ι) (v : ℝ), v ∈ V →
      p m v * thresholdStrategy (θ₁ m) v = p m v * thresholdStrategy (θ₂ m) v)
    (n : ι) :
    libraNodeUpdate V h0V p ψ θ₁ n = libraNodeUpdate V h0V p ψ θ₂ n := by
  have htx_eq : ∀ m : ι,
      expectedTxProb V (p m) (thresholdStrategy (θ₁ m)) =
        expectedTxProb V (p m) (thresholdStrategy (θ₂ m)) := fun m ↦
    Finset.sum_congr rfl fun v hv ↦ hpw m v hv
  have hsil_eq :
      otherSilenceProb V p (thresholdProfile θ₁) n =
        otherSilenceProb V p (thresholdProfile θ₂) n := by
    rw [otherSilenceProb_def, otherSilenceProb_def]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [thresholdProfile_def, thresholdProfile_def, htx_eq l]
  have hbr_eq : thresholdBestResponse V p ψ θ₁ n = thresholdBestResponse V p ψ θ₂ n := by
    rw [← bestResponseThreshold_thresholdProfile_eq, ← bestResponseThreshold_thresholdProfile_eq,
      bestResponseThreshold_def, bestResponseThreshold_def, hsil_eq]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thresholdProfile_def, thresholdProfile_def, htx_eq m]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h1 := hpw m u hu
    calc
      u * p m u * thresholdStrategy (θ₁ m) u = u * (p m u * thresholdStrategy (θ₁ m) u) := by ring
      _ = u * (p m u * thresholdStrategy (θ₂ m) u) := by rw [h1]
      _ = u * p m u * thresholdStrategy (θ₂ m) u := by ring
  rw [libraNodeUpdate_def, libraNodeUpdate_def]
  simp only [hsil_eq, hbr_eq]

private lemma foldl_congr_of_pw {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) {θ₁ θ₂ : ι → ℝ}
    (hpw : ∀ (m : ι) (v : ℝ), v ∈ V →
      p m v * thresholdStrategy (θ₁ m) v = p m v * thresholdStrategy (θ₂ m) v) :
    ∀ n ∈ order,
      libraRound V h0V p ψ order θ₁ n = libraRound V h0V p ψ order θ₂ n := by
  rw [libraRound_def, libraRound_def]
  induction order generalizing θ₁ θ₂ with
  | nil => intro n hn; exact absurd hn List.not_mem_nil
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hupd_eq := libraNodeUpdate_congr_of_pw h0V p ψ hpw a
    have hpw' : ∀ (m : ι) (v : ℝ), v ∈ V →
        p m v * thresholdStrategy (Function.update θ₁ a (libraNodeUpdate V h0V p ψ θ₁ a) m) v =
          p m v * thresholdStrategy
            (Function.update θ₂ a (libraNodeUpdate V h0V p ψ θ₂ a) m) v := by
      intro m v hv; by_cases hma : m = a
      · subst hma; simp only [Function.update_self, hupd_eq]
      · simp only [Function.update_of_ne hma]; exact hpw m v hv
    intro n hn; rcases List.mem_cons.mp hn with rfl | hn_rest
    · by_cases h_in : n ∈ rest
      · exact ih hpw' n h_in
      · rw [foldl_update_eq_of_notMem V h0V p ψ rest _ h_in,
          foldl_update_eq_of_notMem V h0V p ψ rest _ h_in]
        simp only [Function.update_self, hupd_eq]
    · exact ih hpw' n hn_rest

private lemma libraRound_tx_le_and_stationary {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι) (θ : ι → ℝ)
    (hrew : thresholdExpectedReward V p ψ (libraRound V h0V p ψ order θ) =
      thresholdExpectedReward V p ψ θ) :
    totalThresholdTxProb V p (libraRound V h0V p ψ order θ) ≤ totalThresholdTxProb V p θ ∧
    (totalThresholdTxProb V p (libraRound V h0V p ψ order θ) = totalThresholdTxProb V p θ →
      (∀ (m : ι) (v : ℝ), v ∈ V →
        p m v * thresholdStrategy (libraRound V h0V p ψ order θ m) v =
          p m v * thresholdStrategy (θ m) v) ∧
      (∀ n ∈ order, libraRound V h0V p ψ order θ n = libraNodeUpdate V h0V p ψ θ n) ∧
      libraRound V h0V p ψ order (libraRound V h0V p ψ order θ) =
        libraRound V h0V p ψ order θ) := by
  rw [libraRound_def] at hrew ⊢
  induction order generalizing θ with
  | nil => simp [libraRound_def]
  | cons a rest ih =>
    simp only [List.foldl_cons] at hrew ⊢
    let θ₁ := Function.update θ a (libraNodeUpdate V h0V p ψ θ a)
    have hr1 := thresholdExpectedReward_le_nodeUpdate h0V hV hp_nonneg hp_sum hψ θ a
    have hr2 : thresholdExpectedReward V p ψ θ₁ ≤
        thresholdExpectedReward V p ψ (libraRound V h0V p ψ rest θ₁) :=
      thresholdExpectedReward_le_libraRound h0V hV hp_nonneg hp_sum hψ rest θ₁
    rw [libraRound_def] at hr2
    have hrew1 : thresholdExpectedReward V p ψ θ₁ = thresholdExpectedReward V p ψ θ := by linarith
    have hrew2 :
        thresholdExpectedReward V p ψ
          (rest.foldl (fun cur n ↦ Function.update cur n (libraNodeUpdate V h0V p ψ cur n)) θ₁) =
        thresholdExpectedReward V p ψ θ₁ := by linarith
    obtain ⟨htx_le1, hpw1_imp⟩ := nodeUpdate_tx_le_and_pw_of_eq h0V hV hp_nonneg hp_sum hψ hrew1
    obtain ⟨htx_le2, hstat2⟩ := ih θ₁ hrew2
    refine ⟨htx_le2.trans htx_le1, fun htx_eq ↦ ?_⟩
    have htx1 : totalThresholdTxProb V p θ₁ = totalThresholdTxProb V p θ := by linarith
    have htx2 :
        totalThresholdTxProb V p
          (rest.foldl (fun cur n ↦ Function.update cur n (libraNodeUpdate V h0V p ψ cur n)) θ₁) =
        totalThresholdTxProb V p θ₁ := by linarith
    have hpw1 := hpw1_imp htx1
    obtain ⟨hpw2, hmem2, _⟩ := hstat2 htx2
    let θ_end :=
      rest.foldl (fun cur n ↦ Function.update cur n (libraNodeUpdate V h0V p ψ cur n)) θ₁
    have hpw_end : ∀ (m : ι) (v : ℝ), v ∈ V →
        p m v * thresholdStrategy (θ_end m) v = p m v * thresholdStrategy (θ m) v :=
      fun m v hv ↦ (hpw2 m v hv).trans (hpw1 m v hv)
    have h_all_mem : ∀ n ∈ a :: rest, θ_end n = libraNodeUpdate V h0V p ψ θ n := by
      intro n hn; dsimp only [θ_end]; rcases List.mem_cons.mp hn with rfl | hn_rest
      · by_cases h_in : n ∈ rest
        · rw [hmem2 n h_in, libraNodeUpdate_congr_of_pw h0V p ψ hpw1 n]
        · rw [foldl_update_eq_of_notMem V h0V p ψ rest _ h_in]; simp only [θ₁, Function.update_self]
      · rw [hmem2 n hn_rest, libraNodeUpdate_congr_of_pw h0V p ψ hpw1 n]
    refine ⟨hpw_end, h_all_mem, ?_⟩
    funext n; by_cases hn_in : n ∈ a :: rest
    · have hc := foldl_congr_of_pw h0V p ψ (a :: rest) hpw_end n hn_in
      rw [libraRound_def, libraRound_def] at hc; exact hc
    · exact foldl_update_eq_of_notMem V h0V p ψ (a :: rest) θ_end hn_in

/-- **Finite convergence of LIBRA**: starting from any threshold vector
$\boldsymbol{\theta}^{(0)} \in V^{\mathcal{N}}$, `libraIterate` reaches a fixed point of
`libraRound` in at most $|V|^{|\mathcal{N}|}$ rounds. -/
theorem exists_libraRound_fixedPoint {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι) {θ₀ : ι → ℝ}
    (hθ₀ : θ₀ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ))) :
    ∃ k ≤ V.card ^ Fintype.card ι,
      libraRound V h0V p ψ order (libraIterate V h0V p ψ order θ₀ k) =
        libraIterate V h0V p ψ order θ₀ k := by
  let M : ℕ := V.card ^ Fintype.card ι
  let Grid : Finset (ι → ℝ) := Fintype.piFinset (fun _ : ι ↦ V)
  have h_card : Grid.card = M := by simp [Grid, M, Fintype.card_piFinset]
  have h_lt : Grid.card < (Finset.range (M + 1)).card := by
    rw [Finset.card_range, h_card]; omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq_val⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := libraIterate V h0V p ψ order θ₀) h_lt
      fun k _ ↦ Fintype.mem_piFinset.mpr fun i ↦ libraIterate_mem_pi V h0V p ψ order hθ₀ k i trivial
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ hne.symm heq_val.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hk₁_le : k₁ ≤ M := by have := Finset.mem_range.mp hk₁; omega
  have h_rew_mono : ∀ a b : ℕ, a ≤ b →
      thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ a) ≤
        thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ b) := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      rw [libraIterate_succ]
      exact ih.trans (thresholdExpectedReward_le_libraRound h0V hV hp_nonneg hp_sum hψ order _)
  have h_rew_eq :
      thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ (k₁ + 1)) =
        thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ k₁) := by
    have h1 := h_rew_mono k₁ (k₁ + 1) (Nat.le_succ k₁)
    have h2 := h_rew_mono (k₁ + 1) k₂ hlt
    rw [← heq_val] at h2; linarith
  have h_tx_from : ∀ b : ℕ, k₁ + 1 ≤ b → b ≤ k₂ →
      totalThresholdTxProb V p (libraIterate V h0V p ψ order θ₀ b) ≤
        totalThresholdTxProb V p (libraIterate V h0V p ψ order θ₀ (k₁ + 1)) := by
    intro b hab hb_le; induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      have h_rew_b :
          thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ (b + 1)) =
            thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ b) := by
        have h1 := h_rew_mono k₁ b (Nat.le_of_succ_le hab)
        have h2 := h_rew_mono b (b + 1) (Nat.le_succ b)
        have h3 := h_rew_mono (b + 1) k₂ hb_le
        rw [← heq_val] at h3; linarith
      rw [libraIterate_succ] at h_rew_b ⊢
      exact (libraRound_tx_le_and_stationary h0V hV hp_nonneg hp_sum hψ order _ h_rew_b).1.trans
        (ih (Nat.le_of_succ_le hb_le))
  rw [libraIterate_succ] at h_rew_eq
  have h_stat_pair := libraRound_tx_le_and_stationary h0V hV hp_nonneg hp_sum hψ order _ h_rew_eq
  have h_tx_eq :
      totalThresholdTxProb V p (libraRound V h0V p ψ order (libraIterate V h0V p ψ order θ₀ k₁)) =
        totalThresholdTxProb V p (libraIterate V h0V p ψ order θ₀ k₁) := by
    have h1 := h_stat_pair.1
    have h2 := h_tx_from k₂ hlt le_rfl
    rw [← heq_val, libraIterate_succ] at h2; linarith
  have h_stat := h_stat_pair.2 h_tx_eq
  have h_const_from : ∀ d : ℕ,
      libraIterate V h0V p ψ order θ₀ (k₁ + 1 + d) =
        libraIterate V h0V p ψ order θ₀ (k₁ + 1) := by
    intro d; induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, libraIterate_succ, ih, libraIterate_succ, h_stat.2.2]
  have hk₂_eq : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := Nat.add_sub_of_le hlt
  have h_fix : libraRound V h0V p ψ order (libraIterate V h0V p ψ order θ₀ k₁) =
      libraIterate V h0V p ψ order θ₀ k₁ := by
    rw [← libraIterate_succ, ← h_const_from (k₂ - (k₁ + 1)), hk₂_eq, heq_val]
  exact ⟨k₁, hk₁_le, h_fix⟩

/-- **Nash equilibrium at LIBRA fixed points**: if `order` visits every node (`∀ n, n ∈ order`) and
`θ*` is a fixed point of `libraRound`, then `thresholdProfile θ*` is a constrained pure Nash
equilibrium of the full discrete GoMA game on `strategyBox ι V`. -/
theorem libraRound_fixedPoint_isNashEquilibriumOn {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι) (horder : ∀ n : ι, n ∈ order)
    {θ_star : ι → ℝ}
    (hfix : libraRound V h0V p ψ order θ_star = θ_star) :
    GameTheory.IsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ)
      (thresholdProfile θ_star) := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  intro n
  have h_fixed_n : libraNodeUpdate V h0V p ψ θ_star n = θ_star n := by
    have hrew : thresholdExpectedReward V p ψ (libraRound V h0V p ψ order θ_star) =
        thresholdExpectedReward V p ψ θ_star := by rw [hfix]
    have htx : totalThresholdTxProb V p (libraRound V h0V p ψ order θ_star) =
        totalThresholdTxProb V p θ_star := by rw [hfix]
    have hmem :=
      ((libraRound_tx_le_and_stationary h0V hV hp_nonneg hp_sum hψ order θ_star hrew).2 htx).2.1
        n (horder n)
    rw [hfix] at hmem; exact hmem.symm
  have hbr := isBestResponseOn_thresholdStrategy_libraNodeUpdate h0V (p := p) (ψ := ψ)
    (θ := θ_star) (n := n) hV hp_nonneg hp_sum hψ
  refine ⟨thresholdStrategy_mem_strategyBox V n _, fun g hg ↦ ?_⟩
  simp only [gomaUtility_apply]
  have h1 := hbr.le hg
  simp only [thresholdProfile_def] at h1 ⊢
  rw [← h_fixed_n]; exact h1

/-- Equal-value initialization profile $\boldsymbol{\theta}^{(0)} = v_{\mathrm{eq}}^* \mathbf{1}$
for Algorithm 1 (`alg:ibr`), setting every node's initial threshold to
`optimalEqualValueDiscrete V hV p ψ`. -/
noncomputable def libraEqualValueInit (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ)
    (ψ : ℝ) : ι → ℝ :=
  fun _ ↦ optimalEqualValueDiscrete V hV p ψ

/-- Definitional equation for `libraEqualValueInit`. -/
theorem libraEqualValueInit_def (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    libraEqualValueInit V hV p ψ = fun _ ↦ optimalEqualValueDiscrete V hV p ψ := by
  unfold libraEqualValueInit; rfl

/-- Application lemma for `libraEqualValueInit`. -/
@[simp]
theorem libraEqualValueInit_apply (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (n : ι) :
    libraEqualValueInit V hV p ψ n = optimalEqualValueDiscrete V hV p ψ := by
  unfold libraEqualValueInit; rfl

/-- `libraEqualValueInit` lies in the discrete threshold grid $V^{\mathcal{N}}$. -/
theorem libraEqualValueInit_mem_pi (V : Finset ℝ) (hV : V.Nonempty) (p : ι → ℝ → ℝ) (ψ : ℝ) :
    libraEqualValueInit V hV p ψ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)) := by
  intro _ _
  rw [libraEqualValueInit_apply]
  exact optimalEqualValueDiscrete_mem V hV p ψ

/-- Full Algorithm 1 (`alg:ibr`) trajectory starting from the optimal equal-value initialization
`libraEqualValueInit V ⟨0, h0V⟩ p ψ`. -/
noncomputable def libraAlgorithmRun (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (k : ℕ) : ι → ℝ :=
  libraIterate V h0V p ψ order (libraEqualValueInit V ⟨0, h0V⟩ p ψ) k

/-- Definitional equation for `libraAlgorithmRun`. -/
theorem libraAlgorithmRun_def (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (k : ℕ) :
    libraAlgorithmRun V h0V p ψ order k =
      libraIterate V h0V p ψ order (libraEqualValueInit V ⟨0, h0V⟩ p ψ) k := by
  unfold libraAlgorithmRun; rfl

/-- Every iterate of `libraAlgorithmRun` lies in the discrete threshold grid $V^{\mathcal{N}}$. -/
theorem libraAlgorithmRun_mem_pi (V : Finset ℝ) (h0V : (0 : ℝ) ∈ V) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (order : List ι) (k : ℕ) :
    libraAlgorithmRun V h0V p ψ order k ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)) := by
  rw [libraAlgorithmRun_def]
  exact libraIterate_mem_pi V h0V p ψ order (libraEqualValueInit_mem_pi V ⟨0, h0V⟩ p ψ) k

private lemma thresholdExpectedReward_le_libraIterate {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι) (θ₀ : ι → ℝ) (k : ℕ) :
    thresholdExpectedReward V p ψ θ₀ ≤
      thresholdExpectedReward V p ψ (libraIterate V h0V p ψ order θ₀ k) := by
  induction k with
  | zero => rw [libraIterate_zero]
  | succ k ih =>
    rw [libraIterate_succ]
    exact ih.trans (thresholdExpectedReward_le_libraRound h0V hV hp_nonneg hp_sum hψ order _)

/-- **End-to-end correctness of LIBRA (Algorithm 1)**: starting from the optimal discrete
equal-value initialization `libraEqualValueInit`, `libraAlgorithmRun` reaches a fixed point
within at most $|V|^{|\mathcal{N}|}$ rounds whose threshold expected reward dominates every
equal-value threshold in `V` and whose induced threshold profile is a constrained pure Nash
equilibrium on `strategyBox ι V`. -/
theorem exists_libraAlgorithm_fixedPoint_isNashEquilibriumOn {V : Finset ℝ} (h0V : (0 : ℝ) ∈ V)
    {p : ι → ℝ → ℝ} {ψ : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hψ : 0 ≤ ψ) (order : List ι)
    (horder : ∀ n : ι, n ∈ order) :
    ∃ k ≤ V.card ^ Fintype.card ι,
      libraAlgorithmRun V h0V p ψ order (k + 1) = libraAlgorithmRun V h0V p ψ order k ∧
      (∀ v ∈ V, equalValueDiscreteReward V p ψ v ≤
        thresholdExpectedReward V p ψ (libraAlgorithmRun V h0V p ψ order k)) ∧
      GameTheory.IsNashEquilibriumOn (strategyBox ι V) (gomaUtility V p ψ)
        (thresholdProfile (libraAlgorithmRun V h0V p ψ order k)) := by
  let θ₀ : ι → ℝ := libraEqualValueInit V ⟨0, h0V⟩ p ψ
  have hθ₀ : θ₀ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)) :=
    libraEqualValueInit_mem_pi V ⟨0, h0V⟩ p ψ
  obtain ⟨k, hk, hfix⟩ :=
    exists_libraRound_fixedPoint h0V hV hp_nonneg hp_sum hψ order hθ₀
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · rw [libraAlgorithmRun_def, libraAlgorithmRun_def, libraIterate_succ]
    exact hfix
  · intro v hv
    calc
      equalValueDiscreteReward V p ψ v
        ≤ equalValueDiscreteReward V p ψ (optimalEqualValueDiscrete V ⟨0, h0V⟩ p ψ) :=
          le_equalValueDiscreteReward_optimalEqualValueDiscrete V ⟨0, h0V⟩ p ψ hv
      _ = thresholdExpectedReward V p ψ θ₀ := by
          rw [equalValueDiscreteReward_def, ← libraEqualValueInit_def V ⟨0, h0V⟩ p ψ]
      _ ≤ thresholdExpectedReward V p ψ (libraAlgorithmRun V h0V p ψ order k) := by
          rw [libraAlgorithmRun_def]
          exact thresholdExpectedReward_le_libraIterate h0V hV hp_nonneg hp_sum hψ order θ₀ k
  · rw [libraAlgorithmRun_def]
    exact libraRound_fixedPoint_isNashEquilibriumOn h0V hV hp_nonneg hp_sum hψ order horder hfix

end LibraAlgorithm

section EnergyAndFairness

/-- Aggregate expected transmission rate $E = \sum_{n \in \mathcal{N}} \bar{x}_n$ (energy cost
proxy in Section VI). -/
noncomputable def totalTxRate {ι : Type*} [Fintype ι] (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (x : ι → ℝ → ℝ) : ℝ :=
  ∑ n : ι, expectedTxProb V (p n) (x n)

/-- Definitional equation for `totalTxRate`. -/
theorem totalTxRate_def {ι : Type*} [Fintype ι] (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ) :
    totalTxRate V p x = ∑ n : ι, expectedTxProb V (p n) (x n) := by
  unfold totalTxRate; rfl

/-- Under `cdnsStrategy k`, the aggregate expected transmission rate equals `1`. -/
theorem totalTxRate_cdnsStrategy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (k : ι) (hp_sum : ∑ v ∈ V, p k v = 1) :
    totalTxRate V p (cdnsStrategy k) = 1 := by
  rw [totalTxRate_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    Finset.sum_eq_zero fun n hn ↦
      expectedTxProb_cdnsStrategy_of_ne V p (Finset.ne_of_mem_erase hn),
    add_zero, expectedTxProb_cdnsStrategy_self V p k hp_sum]

/-- Jain Fairness Index
$\mathcal{J}(\mathbf{r}) = \frac{(\sum_{n=1}^N r_n)^2}{N \sum_{n=1}^N r_n^2}$
(Equation (21)). -/
noncomputable def jainFairnessIndex {N : ℕ} (r : Fin N → ℝ) : ℝ :=
  (∑ n, r n) ^ 2 / ((N : ℝ) * ∑ n, (r n) ^ 2)

/-- Definitional equation for `jainFairnessIndex`. -/
theorem jainFairnessIndex_def {N : ℕ} (r : Fin N → ℝ) :
    jainFairnessIndex r = (∑ n, r n) ^ 2 / ((N : ℝ) * ∑ n, (r n) ^ 2) := by
  unfold jainFairnessIndex; rfl

/-- Nonnegativity of `jainFairnessIndex`. -/
theorem jainFairnessIndex_nonneg {N : ℕ} (r : Fin N → ℝ) : 0 ≤ jainFairnessIndex r := by
  rw [jainFairnessIndex_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun n _ ↦ sq_nonneg (r n)))

/-- Upper bound `jainFairnessIndex r ≤ 1` via the Cauchy–Schwarz inequality. -/
theorem jainFairnessIndex_le_one {N : ℕ} (r : Fin N → ℝ) : jainFairnessIndex r ≤ 1 := by
  rw [jainFairnessIndex_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (fun _ : Fin N ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm _ (N : ℝ)]
    at hcs
  rcases eq_or_lt_of_le
      (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun n _ ↦ sq_nonneg (r n))) with
    h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hcs

/-- Equal transmission rates `c ≠ 0` across `N > 0` nodes achieve maximum Jain fairness `1`. -/
theorem jainFairnessIndex_eq_one_of_const {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : c ≠ 0) :
    jainFairnessIndex (fun _ : Fin N ↦ c) = 1 := by
  rw [jainFairnessIndex_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show ((N : ℝ) * c) ^ 2 = (N : ℝ) * ((N : ℝ) * c ^ 2) by ring]
  exact div_self (mul_ne_zero hN_ne (mul_ne_zero hN_ne (pow_ne_zero 2 hc)))

/-- Under cDNS (`1` for node `k` and `0` for all other nodes), the Jain Fairness Index equals
`1 / N`. -/
theorem jainFairnessIndex_cdns {N : ℕ} (k : Fin N) :
    jainFairnessIndex (fun n : Fin N ↦ if n = k then (1 : ℝ) else 0) = 1 / (N : ℝ) := by
  rw [jainFairnessIndex_def]
  have h1 : (∑ n : Fin N, if n = k then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq']
  have h2 : (∑ n : Fin N, (if n = k then (1 : ℝ) else 0) ^ 2) = 1 := by
    simp_rw [show ∀ n : Fin N, (if n = k then (1 : ℝ) else 0) ^ 2 = if n = k then (1 : ℝ) else 0
      from fun n ↦ by split_ifs <;> norm_num]
    exact h1
  rw [h1, h2, one_pow, mul_one]

end EnergyAndFairness

end Papers.arxiv_2508_19141

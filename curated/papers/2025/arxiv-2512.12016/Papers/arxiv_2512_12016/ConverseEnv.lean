module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.Defs
public import Papers.arxiv_2512_12016.AnalyticLemmas
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Converse Environments, Capacity CDFs, and Mean-Service Slack

This module constructs the geometric rate grid, intervals, Stieltjes capacity distributions,
infinite-horizon product probability spaces, exact tail probabilities (including jump points),
per-slot Bernoulli KL bounds, and mean-service slack bounds for Section III and Appendix D of Mevan
Wijewardena, Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server
Queue* (`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».conversePoint`, `converseInterval`, `converseEnvCount`,
  `two_mul_lt_converseInterval_width`, `tendsto_conversePoint_atTop`,
  `converseInterval_width_lt_three_mul`, `Icc_conversePoint_subset_Ico`, `converseEnvCount_bounds`.
* `Papers.«arxiv-2512.12016».converseCdf0`, `converseCdf`, `ConverseSampleSpace`,
  `converseEnvMeasure`, `converseArrival`, `converseCapacity`,
  `isIIDQueueChannel_converseEnvMeasure`, `converseTailProb0`, `converseTailProb`,
  `measureReal_le_converseCapacity`, `binaryKLDiv_converseTailProb_le`,
  `meanService_conversePoint_succ`, `meanService_converseEnvMeasure_le`,
  `hasCapacitySlack_converseEnvMeasure`.

## Source correspondence

* `\label{eqn:x_def}`, `\label{eqn:int_x_k}`, `\label{eqn:K_def}`, Claims 1–2,
  Lemma `\label{lemma:ref_def_lemma}` (`main.tex:581-625`, `1341-1353`) -> `conversePoint`,
  `converseInterval`, `converseEnvCount`, `two_mul_lt_converseInterval_width`,
  `tendsto_conversePoint_atTop`, `converseInterval_width_lt_three_mul`,
  `Icc_conversePoint_subset_Ico`, `converseEnvCount_bounds`
* CDFs, `\label{eqn:g_k_def}`, Claim 3, Bernoulli KL bound (`main.tex:627-650`, `1378-1393`,
  `1431-1469`) -> `converseCdf0`, `converseCdf`, `converseEnvMeasure`,
  `isIIDQueueChannel_converseEnvMeasure`, `measureReal_le_converseCapacity`,
  `binaryKLDiv_converseTailProb_le`, `meanService_converseEnvMeasure_eq`,
  `meanService_conversePoint_succ`, `meanService_converseEnvMeasure_le`,
  `hasCapacitySlack_converseEnvMeasure`
-/

public section
namespace Papers.arxiv_2512_12016
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

/-! ### Preliminary geometric grid, intervals, and environment count -/

/-- Geometric rate grid `x_k` starting at `x_1 = 7 / 12` and satisfying
`x_{k+1} = x_k (1 + 2 ε / (1 / 2 - ε))` for `k ≥ 1` (with `x_0 = 7 / 12`). -/
noncomputable def conversePoint (ε : ℝ) : ℕ → ℝ
  | 0 => 7 / 12 | 1 => 7 / 12 | k + 2 => conversePoint ε (k + 1) * (1 + 2 * ε / (1 / 2 - ε))
@[simp] lemma conversePoint_zero (ε : ℝ) : conversePoint ε 0 = 7 / 12 := by rfl
@[simp] lemma conversePoint_one (ε : ℝ) : conversePoint ε 1 = 7 / 12 := by rfl
lemma conversePoint_succ (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    conversePoint ε (k + 1) = conversePoint ε k * (1 + 2 * ε / (1 / 2 - ε)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
lemma conversePoint_eq_pow (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    conversePoint ε k = (7 / 12) * (1 + 2 * ε / (1 / 2 - ε)) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [conversePoint_succ ε hm, ih, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, mul_assoc]

/-- Half-open rate interval `ℐ_k = (x_k, x_{k+1}]` associated with the `k`-th converse grid step. -/
noncomputable def converseInterval (ε : ℝ) (k : ℕ) : Set ℝ :=
  Set.Ioc (conversePoint ε k) (conversePoint ε (k + 1))
lemma converseInterval_def (ε : ℝ) (k : ℕ) :
    converseInterval ε k = Set.Ioc (conversePoint ε k) (conversePoint ε (k + 1)) := by rfl
@[simp] lemma mem_converseInterval {ε : ℝ} {k : ℕ} {x : ℝ} :
    x ∈ converseInterval ε k ↔ conversePoint ε k < x ∧ x ≤ conversePoint ε (k + 1) := Set.mem_Ioc
/-- Decidability of membership in `converseInterval ε k`. -/
noncomputable instance instDecidableMemConverseInterval (ε : ℝ) (k : ℕ) (x : ℝ) :
    Decidable (x ∈ converseInterval ε k) :=
  inferInstanceAs (Decidable (conversePoint ε k < x ∧ x ≤ conversePoint ε (k + 1)))
lemma seven_twelfths_le_conversePoint {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : 1 ≤ k) : 7 / 12 ≤ conversePoint ε k := by
  rw [conversePoint_eq_pow ε hk]; linarith [one_le_pow₀ (n := k - 1)
    (le_add_of_nonneg_right (div_nonneg (by linarith : 0 ≤ 2 * ε) (by linarith : 0 ≤ 1 / 2 - ε)))]

/-- For `0 < ε ≤ 1 / 144` and every `k ≥ 1`, `|ℐ_k| = x_{k+1} - x_k > 2 ε`. -/
theorem two_mul_lt_converseInterval_width {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : 1 ≤ k) : 2 * ε < conversePoint ε (k + 1) - conversePoint ε k := by
  rw [conversePoint_succ ε hk, show conversePoint ε k * (1 + 2 * ε / (1 / 2 - ε)) -
    conversePoint ε k = 2 * conversePoint ε k * ε / (1 / 2 - ε) by ring, lt_div_iff₀ (by linarith)]
  nlinarith [seven_twelfths_le_conversePoint hε0 hε1 hk]
lemma strictMonoOn_conversePoint {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    StrictMonoOn (conversePoint ε) (Set.Ici 1) := by
  intro j hj k _ hjk; induction k, hjk using Nat.le_induction with
  | base => linarith [two_mul_lt_converseInterval_width hε0 hε1 (hj : 1 ≤ j)]
  | succ m _ ih =>
    have hm1 : 1 ≤ m := by have : 1 ≤ j := hj; omega
    linarith [ih (Set.mem_Ici.mpr hm1), two_mul_lt_converseInterval_width hε0 hε1 hm1]
private lemma disjoint_converseInterval_of_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    Disjoint (converseInterval ε j) (converseInterval ε k) := by
  rw [Set.disjoint_iff]; rintro x ⟨hxj, hxk⟩; rw [mem_converseInterval] at hxj hxk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hlt
  · linarith
  · linarith [strictMonoOn_conversePoint hε0 hε1 (Set.mem_Ici.mpr (by omega))
      (Set.mem_Ici.mpr (by omega)) hlt]
lemma pairwiseDisjoint_converseInterval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    Set.PairwiseDisjoint (Set.Ici 1) (converseInterval ε) := fun _ hj _ hk hjk ↦
  (lt_or_gt_of_ne hjk).elim (disjoint_converseInterval_of_lt hε0 hε1 hj)
    fun hgt ↦ (disjoint_converseInterval_of_lt hε0 hε1 hk hgt).symm
private lemma conversePoint_ge_linear {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : 1 ≤ k) : 7 / 12 + 2 * ε * ((k - 1 : ℕ) : ℝ) ≤ conversePoint ε k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega]; push_cast; ring]
    linarith [two_mul_lt_converseInterval_width hε0 hε1 hm]

/-- For `0 < ε ≤ 1 / 144`, the rate sequence `conversePoint ε k` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_conversePoint_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    Tendsto (conversePoint ε) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_gt ((b - 7 / 12) / (2 * ε))
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hN_le : (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k - 1)
  nlinarith [conversePoint_ge_linear hε0 hε1 (by omega : 1 ≤ k),
    (div_lt_iff₀ (by linarith : 0 < 2 * ε)).mp hN]
private lemma exists_conversePoint_ge_two_thirds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    ∃ k, 1 ≤ k ∧ 2 / 3 ≤ conversePoint ε (k + 1) := by
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_conversePoint_atTop hε0 hε1)) (2 / 3)
  exact ⟨max 1 M, le_max_left 1 M, hM (max 1 M + 1) (by omega)⟩

/-- Number of converse environments `K = min {k ≥ 1 : 2 / 3 ≤ x_{k+1}}` (`0` outside valid `ε`). -/
noncomputable def converseEnvCount (ε : ℝ) : ℕ := by
  classical exact if h : ∃ k, 1 ≤ k ∧ 2 / 3 ≤ conversePoint ε (k + 1) then Nat.find h else 0
lemma one_le_converseEnvCount {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    1 ≤ converseEnvCount ε := by
  classical have hex := exists_conversePoint_ge_two_thirds hε0 hε1
  unfold converseEnvCount; rw [dite_eq_left hex]; exact (Nat.find_spec hex).1
lemma two_thirds_le_conversePoint_succ_count {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    2 / 3 ≤ conversePoint ε (converseEnvCount ε + 1) := by
  classical have hex := exists_conversePoint_ge_two_thirds hε0 hε1
  unfold converseEnvCount; rw [dite_eq_left hex]; exact (Nat.find_spec hex).2
lemma conversePoint_lt_two_thirds_of_le_count {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) : conversePoint ε k < 2 / 3 := by
  classical obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk; rcases eq_or_lt_of_le hk1 with rfl | hgt
  · rw [conversePoint_one]; norm_num
  · have hex := exists_conversePoint_ge_two_thirds hε0 hε1
    unfold converseEnvCount at hk2; rw [dite_eq_left hex] at hk2
    have hmin := Nat.find_min hex (by omega : k - 1 < Nat.find hex)
    push Not at hmin; simpa [show k - 1 + 1 = k by omega] using hmin (by omega)
lemma two_thirds_mem_converseInterval_count {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    (2 : ℝ) / 3 ∈ converseInterval ε (converseEnvCount ε) :=
  mem_converseInterval.mpr ⟨conversePoint_lt_two_thirds_of_le_count hε0 hε1
    (mem_Icc.mpr ⟨one_le_converseEnvCount hε0 hε1, le_rfl⟩),
    two_thirds_le_conversePoint_succ_count hε0 hε1⟩

/-- For `0 < ε ≤ 1 / 144` and every `k ∈ {1, ..., K}`, `|ℐ_k| = x_{k+1} - x_k < 3 ε`. -/
theorem converseInterval_width_lt_three_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    conversePoint ε (k + 1) - conversePoint ε k < 3 * ε := by
  rw [conversePoint_succ ε (mem_Icc.mp hk).1, show conversePoint ε k * (1 + 2 * ε / (1 / 2 - ε)) -
    conversePoint ε k = 2 * conversePoint ε k * ε / (1 / 2 - ε) by ring, div_lt_iff₀ (by linarith)]
  nlinarith [conversePoint_lt_two_thirds_of_le_count hε0 hε1 hk]

/-- For `0 < ε ≤ 1 / 144` and every `k ∈ {1, ..., K}`, `[x_k, x_{k+1}] ⊆ [7 / 12, 1)`. -/
theorem Icc_conversePoint_subset_Ico {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    Set.Icc (conversePoint ε k) (conversePoint ε (k + 1)) ⊆ Set.Ico (7 / 12) 1 :=
  fun _ hx ↦ ⟨(seven_twelfths_le_conversePoint hε0 hε1 (mem_Icc.mp hk).1).trans hx.1,
    by linarith [hx.2, conversePoint_lt_two_thirds_of_le_count hε0 hε1 hk,
      converseInterval_width_lt_three_mul hε0 hε1 hk]⟩
lemma conversePoint_succ_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) : conversePoint ε (k + 1) < 1 :=
  (Icc_conversePoint_subset_Ico hε0 hε1 hk
    ⟨by linarith [two_mul_lt_converseInterval_width hε0 hε1 (mem_Icc.mp hk).1], le_rfl⟩).2

/-- For `0 < ε ≤ 1 / 144`, `K = converseEnvCount ε` satisfies `1 / (36 ε) ≤ K` and `5 ≤ K`. -/
theorem converseEnvCount_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    1 / (36 * ε) ≤ (converseEnvCount ε : ℝ) ∧ 5 ≤ converseEnvCount ε := by
  let K := converseEnvCount ε
  have htel : conversePoint ε (K + 1) - conversePoint ε 1 =
      ∑ i ∈ range K, (conversePoint ε (i + 2) - conversePoint ε (i + 1)) := by
    simpa only [Nat.zero_add] using (sum_range_sub (fun i ↦ conversePoint ε (i + 1)) K).symm
  have hsum_le : ∑ i ∈ range K, (conversePoint ε (i + 2) - conversePoint ε (i + 1)) ≤
      (K : ℝ) * (3 * ε) := (sum_le_sum fun i hi ↦ (converseInterval_width_lt_three_mul hε0 hε1
        (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hi; omega⟩)).le).trans_eq (by simp)
  have hhi := two_thirds_le_conversePoint_succ_count hε0 hε1
  refine ⟨by rw [div_le_iff₀ (by positivity)]; linarith [conversePoint_one ε], ?_⟩; by_contra hlt5
  have hpow_eq := conversePoint_eq_pow ε (by omega : 1 ≤ K + 1)
  rw [show K + 1 - 1 = K by omega] at hpow_eq
  have hratio_le : 1 + 2 * ε / (1 / 2 - ε) ≤ 73 / 71 := by
    linarith [show 2 * ε / (1 / 2 - ε) ≤ 2 / 71 by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith]
  have hpow_le : (1 + 2 * ε / (1 / 2 - ε)) ^ K ≤ ((73 : ℝ) / 71) ^ 4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))
      hratio_le K).trans (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ 4))
  rw [hpow_eq] at hhi; nlinarith [show (7 : ℝ) / 12 * ((73 : ℝ) / 71) ^ 4 < 2 / 3 by norm_num]

/-! ### Stieltjes capacity CDFs for environment `0` and environments `1, ..., K` -/

private noncomputable def piecewiseInvFun (a b c x : ℝ) : ℝ :=
  if x < c then 1 - a / min b (max a x) else if x < 1 then 1 - a / max a x else 1
private lemma continuous_invClampMin {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun y : ℝ ↦ 1 - a / min b (max a y)) := continuous_const.sub (continuous_const.div
  (continuous_const.min (continuous_const.max continuous_id))
  fun y ↦ (lt_min (lt_of_lt_of_le ha hab) (lt_of_lt_of_le ha (le_max_left a y))).ne')
private lemma continuous_invClampMax {a : ℝ} (ha : 0 < a) :
    Continuous (fun y : ℝ ↦ 1 - a / max a y) := continuous_const.sub
  (continuous_const.div (continuous_const.max continuous_id)
    fun y ↦ (lt_of_lt_of_le ha (le_max_left a y)).ne')
private noncomputable def piecewiseInvStieltjes {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (_hbc : b ≤ c) (hc1 : c ≤ 1) : StieltjesFunction ℝ where
  toFun := piecewiseInvFun a b c
  mono' x y hxy := by
    let d : ℝ → ℝ := fun z ↦ if z < c then min b (max a z) else max a z
    have hd_pos : ∀ z : ℝ, 0 < d z := fun z ↦ by
      dsimp only [d]; split_ifs
      · exact lt_min (lt_of_lt_of_le ha hab) (lt_of_lt_of_le ha (le_max_left a z))
      · exact lt_of_lt_of_le ha (le_max_left a z)
    have heq_lt1 : ∀ z < 1, piecewiseInvFun a b c z = 1 - a / d z := fun z hz ↦ by
      unfold piecewiseInvFun; dsimp only [d]; split_ifs <;> rfl
    by_cases hy1 : y < 1
    · rw [heq_lt1 x (lt_of_le_of_lt hxy hy1), heq_lt1 y hy1]
      have hd_mono : d x ≤ d y := by
        dsimp only [d]; split_ifs with hxc hyc hyc
        · exact min_le_min_left b (max_le_max_left a hxy)
        · exact (min_le_left b _).trans (by linarith [le_max_right a y, not_lt.mp hyc])
        · exfalso; linarith
        · exact max_le_max_left a hxy
      linarith [div_le_div_of_nonneg_left ha.le (hd_pos x) hd_mono]
    · rw [show piecewiseInvFun a b c y = 1 by unfold piecewiseInvFun; split_ifs <;> linarith]
      by_cases hx1 : x < 1
      · rw [heq_lt1 x hx1]; linarith [div_nonneg ha.le (hd_pos x).le]
      · unfold piecewiseInvFun; split_ifs <;> linarith
  right_continuous' x := by
    by_cases hxc : x < c
    · refine (continuous_invClampMin ha hab).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [piecewiseInvFun, hxc])
      filter_upwards [Ico_mem_nhdsGE hxc] with y hy; simp [piecewiseInvFun, hy.2]
    · by_cases hx1 : x < 1
      · refine (continuous_invClampMax ha).continuousWithinAt.congr_of_eventuallyEq ?_
          (by simp [piecewiseInvFun, hxc, hx1])
        filter_upwards [Ico_mem_nhdsGE hx1] with y hy
        simp [piecewiseInvFun, show ¬ y < c by linarith [not_lt.mp hxc, hy.1], hy.2]
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
          (by simp [piecewiseInvFun, hxc, hx1])
        filter_upwards [self_mem_nhdsWithin] with y (hy : x ≤ y)
        simp [piecewiseInvFun, show ¬ y < c by linarith [not_lt.mp hxc],
          show ¬ y < 1 by linarith [not_lt.mp hx1]]
private lemma piecewiseInvFun_eq_one {a b c x : ℝ} (hc1 : c ≤ 1) (hx : 1 ≤ x) :
    piecewiseInvFun a b c x = 1 := by unfold piecewiseInvFun; split_ifs <;> linarith
private lemma tendsto_piecewiseInvStieltjes_atBot {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    Tendsto (piecewiseInvStieltjes ha hab hbc hc1) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [Iic_mem_atBot (0 : ℝ)] with x (hx : x ≤ 0)
  change (0 : ℝ) = piecewiseInvFun a b c x; unfold piecewiseInvFun
  simp only [lt_of_le_of_lt hx (lt_of_lt_of_le ha (hab.trans hbc)), ↓reduceIte]
  rw [max_eq_left (hx.trans ha.le), min_eq_right hab, div_self ha.ne', sub_self]
private lemma tendsto_piecewiseInvStieltjes_atTop {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    Tendsto (piecewiseInvStieltjes ha hab hbc hc1) atTop (𝓝 1) := tendsto_const_nhds.congr' <| by
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx; exact (piecewiseInvFun_eq_one hc1 hx).symm

/-- Right-continuous capacity CDF `F_{X_0}` of the unstabilizable reference environment `0`. -/
noncomputable def converseCdf0 (ε : ℝ) : StieltjesFunction ℝ :=
  piecewiseInvStieltjes (a := max (1 / 4) (min (1 / 2) (1 / 2 - ε))) (b := 1) (c := 1)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))) le_rfl le_rfl
lemma converseCdf0_apply {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) (x : ℝ) :
    converseCdf0 ε x =
      if x < 1 / 2 - ε then 0 else if x < 1 then 1 - (1 / 2 - ε) / x else 1 := by
  have ha_eq : max (1 / 4) (min (1 / 2) (1 / 2 - ε)) = 1 / 2 - ε := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have ha_pos : 0 < 1 / 2 - ε := by linarith
  change piecewiseInvFun (max (1 / 4) (min (1 / 2) (1 / 2 - ε))) 1 1 x = _
  rw [ha_eq]; unfold piecewiseInvFun; split_ifs with hx1 hxa
  · rw [max_eq_left hxa.le, min_eq_right (by linarith), div_self ha_pos.ne', sub_self]
  · rw [max_eq_right (not_lt.mp hxa), min_eq_right hx1.le]
  · exfalso; linarith
  · rfl
private noncomputable def converseCdfK {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) : StieltjesFunction ℝ :=
  piecewiseInvStieltjes (a := 1 / 2 - ε) (b := conversePoint ε k) (c := conversePoint ε (k + 1))
    (by linarith) (by linarith [seven_twelfths_le_conversePoint hε0 hε1 (mem_Icc.mp hk).1])
    (by linarith [two_mul_lt_converseInterval_width hε0 hε1 (mem_Icc.mp hk).1])
    (conversePoint_succ_lt_one hε0 hε1 hk).le

/-- Right-continuous capacity CDF `F_{X_k}` of the `k`-th converse environment for
`k ∈ {1, ..., K}`, agreeing with `converseCdf0 ε` at `k = 0` (and outside `{1, ..., K}`). -/
noncomputable def converseCdf (ε : ℝ) (k : ℕ) : StieltjesFunction ℝ := by
  classical exact if h : 0 < ε ∧ ε ≤ 1 / 144 ∧ k ∈ Icc 1 (converseEnvCount ε) then
    converseCdfK h.1 h.2.1 h.2.2 else converseCdf0 ε
@[simp] lemma converseCdf_zero (ε : ℝ) : converseCdf ε 0 = converseCdf0 ε := by
  classical unfold converseCdf; exact dite_eq_right fun h ↦ by have := (mem_Icc.mp h.2.2).1; omega
private lemma converseCdf_eq_piecewise {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) : converseCdf ε k = converseCdfK hε0 hε1 hk := by
  classical unfold converseCdf; exact dite_eq_left ⟨hε0, hε1, hk⟩
lemma converseCdf_apply {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) (x : ℝ) :
    converseCdf ε k x =
      if x < 1 / 2 - ε then 0 else if x < conversePoint ε k then 1 - (1 / 2 - ε) / x
      else if x < conversePoint ε (k + 1) then 1 - (1 / 2 - ε) / conversePoint ε k
      else if x < 1 then 1 - (1 / 2 - ε) / x else 1 := by
  have ha_pos : 0 < 1 / 2 - ε := by linarith
  have hxk_ge := seven_twelfths_le_conversePoint hε0 hε1 (mem_Icc.mp hk).1
  have hxk_lt := two_mul_lt_converseInterval_width hε0 hε1 (mem_Icc.mp hk).1
  rw [converseCdf_eq_piecewise hε0 hε1 hk]
  change piecewiseInvFun (1 / 2 - ε) (conversePoint ε k) (conversePoint ε (k + 1)) x = _
  unfold piecewiseInvFun; by_cases hxc : x < conversePoint ε (k + 1)
  · simp only [hxc, ↓reduceIte]; split_ifs with h1 h2
    · rw [max_eq_left h1.le, min_eq_right (by linarith), div_self ha_pos.ne', sub_self]
    · rw [max_eq_right (not_lt.mp h1), min_eq_right h2.le]
    · rw [max_eq_right (not_lt.mp h1), min_eq_left (not_lt.mp h2)]
  · simp only [hxc, show ¬ x < 1 / 2 - ε by linarith, show ¬ x < conversePoint ε k by linarith,
      ↓reduceIte]; split_ifs with hx1 <;> [rw [max_eq_right (by linarith)]; rfl]
private lemma tendsto_converseCdf_atTop (ε : ℝ) (i : ℕ) :
    Tendsto (converseCdf ε i) atTop (𝓝 1) := by
  classical unfold converseCdf converseCdfK converseCdf0
  split_ifs <;> exact tendsto_piecewiseInvStieltjes_atTop _ _ _ _
/-- Every Stieltjes capacity measure `(converseCdf ε i).measure` is a probability measure. -/
instance instIsProbabilityMeasureConverseCdf (ε : ℝ) (i : ℕ) :
    IsProbabilityMeasure (converseCdf ε i).measure :=
  StieltjesFunction.isProbabilityMeasure (converseCdf ε i)
    (by classical unfold converseCdf converseCdfK converseCdf0
        split_ifs <;> exact tendsto_piecewiseInvStieltjes_atBot _ _ _ _)
    (tendsto_converseCdf_atTop ε i)

/-! ### Product probability spaces, i.i.d. channel processes, and prefix factorization -/

/-- Canonical infinite-horizon sample space `ℕ → Bool × ℝ` carrying binary arrivals and real
capacity draws across slots. -/
abbrev ConverseSampleSpace : Type := ℕ → Bool × ℝ
private noncomputable def fairBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
private instance instIsProbabilityMeasureFairBool : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩
private lemma fairBoolMeasure_singleton (a : Bool) : fairBoolMeasure {a} = (2 : ℝ≥0∞)⁻¹ := by
  cases a <;> simp [fairBoolMeasure]
private noncomputable def converseSlotMeasure (ε : ℝ) (i : ℕ) : Measure (Bool × ℝ) :=
  fairBoolMeasure.prod (converseCdf ε i).measure
private instance instIsProbabilityMeasureSlot (ε : ℝ) (i : ℕ) :
    IsProbabilityMeasure (converseSlotMeasure ε i) := by unfold converseSlotMeasure; infer_instance

/-- Infinite-product probability measure `ℙ^i` on `ConverseSampleSpace` for environment `i`. -/
noncomputable def converseEnvMeasure (ε : ℝ) (i : ℕ) : Measure ConverseSampleSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ converseSlotMeasure ε i)
/-- Every converse environment measure `converseEnvMeasure ε i` is a probability measure. -/
instance instIsProbabilityMeasureConverseEnvMeasure (ε : ℝ) (i : ℕ) :
    IsProbabilityMeasure (converseEnvMeasure ε i) := by unfold converseEnvMeasure; infer_instance

/-- Arrival process `A(t) ∈ {0, 1}` on `ConverseSampleSpace`. -/
def converseArrival (t : ℕ) (ω : ConverseSampleSpace) : ℝ := if (ω t).1 then 1 else 0
@[simp] lemma converseArrival_apply (t : ℕ) (ω : ConverseSampleSpace) :
    converseArrival t ω = if (ω t).1 then 1 else 0 := by rfl
/-- Channel capacity process `C(t) ∈ [0, 1]` on `ConverseSampleSpace`. -/
def converseCapacity (t : ℕ) (ω : ConverseSampleSpace) : ℝ := max 0 (min 1 (ω t).2)
@[simp] lemma converseCapacity_apply (t : ℕ) (ω : ConverseSampleSpace) :
    converseCapacity t ω = max 0 (min 1 (ω t).2) := by rfl
lemma measurable_converseArrival (t : ℕ) : Measurable (converseArrival t) := Measurable.ite
  ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton true))
  measurable_const measurable_const
lemma measurable_converseCapacity (t : ℕ) : Measurable (converseCapacity t) :=
  measurable_const.max (measurable_const.min (measurable_snd.comp (measurable_pi_apply t)))
lemma converseArrival_mem_Icc (t : ℕ) (ω : ConverseSampleSpace) :
    converseArrival t ω ∈ Set.Icc (0 : ℝ) 1 := by unfold converseArrival; cases (ω t).1 <;> simp
lemma converseCapacity_mem_Icc (t : ℕ) (ω : ConverseSampleSpace) :
    converseCapacity t ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Every converse environment `(converseEnvMeasure ε i, converseArrival, converseCapacity)`
satisfies the standing i.i.d. queue-channel assumption. -/
theorem isIIDQueueChannel_converseEnvMeasure (ε : ℝ) (i : ℕ) :
    IsIIDQueueChannel (converseEnvMeasure ε i) converseArrival converseCapacity := by
  have hmp : ∀ t : ℕ, MeasurePreserving (Function.eval t) (converseEnvMeasure ε i)
      (converseSlotMeasure ε i) := fun t ↦ measurePreserving_eval_infinitePi _ t
  have hA : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  have hC : Measurable (fun c : ℝ ↦ max (0 : ℝ) (min 1 c)) :=
    measurable_const.max (measurable_const.min measurable_id)
  refine
    { measurable_arrival := fun t _ ↦ measurable_converseArrival t
      measurable_capacity := fun t _ ↦ measurable_converseCapacity t
      arrival_mem_Icc := fun t _ ω ↦ converseArrival_mem_Icc t ω
      capacity_mem_Icc := fun t _ ω ↦ converseCapacity_mem_Icc t ω
      indep_arrival_capacity := fun t _ ↦ ?_
      iIndepFun_slots := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ converseSlotMeasure ε i)
        (fun _ ↦ (hA.comp measurable_fst).prodMk (hC.comp measurable_snd))).precomp
        Subtype.val_injective
      identDistrib_arrival := fun t _ ↦ (IdentDistrib.mk (measurable_pi_apply t).aemeasurable
        (measurable_pi_apply 1).aemeasurable
        (by rw [(hmp t).map_eq, (hmp 1).map_eq])).comp (hA.comp measurable_fst)
      identDistrib_capacity := fun t _ ↦ (IdentDistrib.mk (measurable_pi_apply t).aemeasurable
        (measurable_pi_apply 1).aemeasurable
        (by rw [(hmp t).map_eq, (hmp 1).map_eq])).comp (hC.comp measurable_snd) }
  have hind_eval : IndepFun (fun ω : ConverseSampleSpace ↦ (ω t).1)
      (fun ω : ConverseSampleSpace ↦ (ω t).2) (converseEnvMeasure ε i) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s₁ s₂ hs₁ hs₂
    rw [show (fun ω : ConverseSampleSpace ↦ (ω t).1) ⁻¹' s₁ ∩
          (fun ω : ConverseSampleSpace ↦ (ω t).2) ⁻¹' s₂ = Function.eval t ⁻¹' (s₁ ×ˢ s₂) from rfl,
      show (fun ω : ConverseSampleSpace ↦ (ω t).1) ⁻¹' s₁ =
          Function.eval t ⁻¹' (s₁ ×ˢ Set.univ) by ext ω; simp,
      show (fun ω : ConverseSampleSpace ↦ (ω t).2) ⁻¹' s₂ =
          Function.eval t ⁻¹' (Set.univ ×ˢ s₂) by ext ω; simp,
      (hmp t).measure_preimage (hs₁.prod hs₂).nullMeasurableSet,
      (hmp t).measure_preimage (hs₁.prod MeasurableSet.univ).nullMeasurableSet,
      (hmp t).measure_preimage (MeasurableSet.univ.prod hs₂).nullMeasurableSet]
    unfold converseSlotMeasure
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, one_mul]
  exact hind_eval.comp hA hC

/-- Every converse environment has expected arrival rate `λ = 1 / 2`. -/
lemma arrivalRate_converseEnvMeasure (ε : ℝ) (i : ℕ) :
    arrivalRate (converseEnvMeasure ε i) converseArrival = 1 / 2 := by
  rw [arrivalRate_def]
  have hmp : MeasurePreserving (fun ω : ConverseSampleSpace ↦ (ω 1).1) (converseEnvMeasure ε i)
      fairBoolMeasure := (measurePreserving_fst (μ := fairBoolMeasure)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ converseSlotMeasure ε i) 1)
  have hA : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  rw [show ∫ ω, converseArrival 1 ω ∂converseEnvMeasure ε i = ∫ b, (if b then (1 : ℝ) else 0)
      ∂((converseEnvMeasure ε i).map (fun ω : ConverseSampleSpace ↦ (ω 1).1)) from
    (integral_map_of_stronglyMeasurable (measurable_fst.comp (measurable_pi_apply 1))
      hA.stronglyMeasurable).symm, hmp.map_eq, integral_fintype Integrable.of_finite]
  simp [Measure.real, fairBoolMeasure_singleton]

/-! ### Exact tail probabilities, Bernoulli KL bound, and discrete Pinsker -/

/-- Exact tail probability `F̃^0(x) = ℙ^0(C(1) ≥ x)` in reference environment `0`. -/
noncomputable def converseTailProb0 (ε x : ℝ) : ℝ :=
  if x ≤ 1 / 2 - ε then 1 else if x ≤ 1 then (1 / 2 - ε) / x else 0
@[simp] lemma converseTailProb0_apply (ε x : ℝ) : converseTailProb0 ε x =
    if x ≤ 1 / 2 - ε then 1 else if x ≤ 1 then (1 / 2 - ε) / x else 0 := by rfl
/-- Exact tail probability `F̃^i(x) = ℙ^i(C(1) ≥ x)` for `i = 0` and `i ∈ {1, ..., K}`. -/
noncomputable def converseTailProb (ε : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then converseTailProb0 ε x else if x ≤ 1 / 2 - ε then 1
  else if x ∈ converseInterval ε i then (1 / 2 - ε) / conversePoint ε i
  else if x ≤ 1 then (1 / 2 - ε) / x else 0
@[simp] lemma converseTailProb_zero (ε x : ℝ) :
    converseTailProb ε 0 x = converseTailProb0 ε x := by simp [converseTailProb]
lemma converseTailProb_of_pos_idx {i : ℕ} (hi : i ≠ 0) (ε x : ℝ) : converseTailProb ε i x =
    (if x ≤ 1 / 2 - ε then 1 else if x ∈ converseInterval ε i then (1 / 2 - ε) / conversePoint ε i
     else if x ≤ 1 then (1 / 2 - ε) / x else 0) := by simp [converseTailProb, hi]
lemma converseTailProb_eq_zero_of_notMem {ε : ℝ} {k : ℕ} {x : ℝ}
    (hk : k ≠ 0) (hx : x ∉ converseInterval ε k) :
    converseTailProb ε k x = converseTailProb ε 0 x := by
  rw [converseTailProb_of_pos_idx hk, converseTailProb_zero, converseTailProb0_apply]; simp [hx]
lemma converseTailProb_of_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : v ∈ converseInterval ε k) :
    converseTailProb ε k v = (1 / 2 - ε) / conversePoint ε k := by
  have hxk_ge := seven_twelfths_le_conversePoint hε0 hε1 hk
  rw [converseTailProb_of_pos_idx (by omega)]
  simp only [show ¬ v ≤ 1 / 2 - ε by linarith [(mem_converseInterval.mp hv).1], hv, ↓reduceIte]
private lemma leftLim_piecewiseInvStieltjes {a b c r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) (hr1 : r ≤ 1) :
    Function.leftLim (piecewiseInvStieltjes ha hab hbc hc1) r =
      if r ≤ c then 1 - a / min b (max a r) else 1 - a / max a r := by
  split_ifs with hrc
  · refine leftLim_eq_of_tendsto (((continuous_invClampMin ha hab).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    change _ = piecewiseInvFun a b c y; simp [piecewiseInvFun, lt_of_lt_of_le hy hrc]
  · push Not at hrc
    refine leftLim_eq_of_tendsto (((continuous_invClampMax ha).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hrc] with y hy; change _ = piecewiseInvFun a b c y
    simp [piecewiseInvFun, not_lt.mpr hy.1.le, lt_of_lt_of_le hy.2 hr1]
private lemma stieltjes_measureReal_Ici {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {i : ℕ} (hi : i ≤ converseEnvCount ε) {r : ℝ} (_hr0 : 0 < r) (hr1 : r ≤ 1) :
    (converseCdf ε i).measure.real (Set.Ici r) = converseTailProb ε i r := by
  rw [Measure.real, StieltjesFunction.measure_Ici _ (tendsto_converseCdf_atTop ε i)]
  have hlim_le : Function.leftLim (converseCdf ε i) r ≤ 1 := by
    refine ((converseCdf ε i).mono.leftLim_le hr1).trans_eq ?_
    classical unfold converseCdf converseCdfK converseCdf0; split_ifs with hcond
    · exact piecewiseInvFun_eq_one (conversePoint_succ_lt_one hcond.1 hcond.2.1 hcond.2.2).le le_rfl
    · exact piecewiseInvFun_eq_one le_rfl le_rfl
  have ha_pos : 0 < 1 / 2 - ε := by linarith
  have hl_eq : 1 - Function.leftLim (converseCdf ε i) r = converseTailProb ε i r := by
    classical rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · have ha_eq : max (1 / 4) (min (1 / 2) (1 / 2 - ε)) = 1 / 2 - ε := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [converseCdf_zero, converseCdf0, leftLim_piecewiseInvStieltjes _ _ _ _ hr1, ha_eq,
        converseTailProb_zero]
      simp only [hr1, ↓reduceIte, converseTailProb0_apply]; split_ifs with h1
      · rw [max_eq_left h1, min_eq_right (by linarith), div_self ha_pos.ne']; ring
      · rw [max_eq_right (not_le.mp h1).le, min_eq_right hr1]; ring
    · have hk : i ∈ Icc 1 (converseEnvCount ε) := mem_Icc.mpr ⟨by omega, hi⟩
      have hxk_ge := seven_twelfths_le_conversePoint hε0 hε1 (by omega : 1 ≤ i)
      have hxk_lt := two_mul_lt_converseInterval_width hε0 hε1 (by omega : 1 ≤ i)
      rw [converseCdf_eq_piecewise hε0 hε1 hk, converseCdfK,
        leftLim_piecewiseInvStieltjes _ _ _ _ hr1, converseTailProb_of_pos_idx (by omega)]
      by_cases hrc : r ≤ conversePoint ε (i + 1)
      · simp only [hrc, hr1, ↓reduceIte]; split_ifs with h1 h2
        · rw [max_eq_left h1, min_eq_right (by linarith), div_self ha_pos.ne']; ring
        · rw [max_eq_right (by linarith [(mem_converseInterval.mp h2).1]),
            min_eq_left (mem_converseInterval.mp h2).1.le]; ring
        · have hr_le_xi : r ≤ conversePoint ε i := by
            by_contra hgt; exact h2 (mem_converseInterval.mpr ⟨not_le.mp hgt, hrc⟩)
          rw [max_eq_right (not_le.mp h1).le, min_eq_right hr_le_xi]; ring
      · have hn2 : r ∉ converseInterval ε i := fun hm ↦ by
          linarith [(mem_converseInterval.mp hm).2, not_le.mp hrc]
        simp only [hrc, show ¬ r ≤ 1 / 2 - ε by linarith [not_le.mp hrc], hn2, hr1, ↓reduceIte]
        rw [max_eq_right (by linarith [not_le.mp hrc])]; ring
  rw [← hl_eq]; exact ENNReal.toReal_ofReal (by linarith)

/-- For every `0 < ε ≤ 1 / 144`, `i ∈ {0, ..., K}`, slot `t`, and threshold `r : ℝ` (including
jump discontinuities `x_{i+1}` and `1`), `ℙ^i(C(t) ≥ r) = converseTailProb ε i r`. -/
theorem measureReal_le_converseCapacity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {i : ℕ} (hi : i ≤ converseEnvCount ε) (t : ℕ) (r : ℝ) :
    (converseEnvMeasure ε i).real {ω | r ≤ converseCapacity t ω} = converseTailProb ε i r := by
  by_cases hr0 : r ≤ 0
  · rw [Set.eq_univ_of_forall (s := {ω | r ≤ converseCapacity t ω}) fun ω ↦
      hr0.trans (converseCapacity_mem_Icc t ω).1, probReal_univ]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · rw [converseTailProb_zero, converseTailProb0_apply]; split_ifs <;> linarith
    · rw [converseTailProb_of_pos_idx (by omega)]; split_ifs <;> linarith
  · push Not at hr0; by_cases hr1 : r ≤ 1
    · have hpre : {ω : ConverseSampleSpace | r ≤ converseCapacity t ω} =
          (fun ω : ConverseSampleSpace ↦ (ω t).2) ⁻¹' Set.Ici r := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, converseCapacity_apply]
        refine ⟨fun h ↦ ?_, fun h ↦ le_max_of_le_right (le_min hr1 h)⟩
        rcases le_total 0 (min 1 (ω t).2) with hnn | hnp
        · rw [max_eq_right hnn] at h; exact h.trans (min_le_right 1 _)
        · rw [max_eq_left hnp] at h; linarith
      have hmp : MeasurePreserving (fun ω : ConverseSampleSpace ↦ (ω t).2)
          (converseEnvMeasure ε i) (converseCdf ε i).measure :=
        (measurePreserving_snd (μ := fairBoolMeasure)).comp
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ converseSlotMeasure ε i) t)
      rw [hpre, Measure.real,
        hmp.measure_preimage (measurableSet_Ici : MeasurableSet (Set.Ici r)).nullMeasurableSet,
        ← Measure.real]; exact stieltjes_measureReal_Ici hε0 hε1 hi hr0 hr1
    · push Not at hr1
      rw [Set.eq_empty_of_forall_notMem (s := {ω | r ≤ converseCapacity t ω})
        fun ω (hω : r ≤ converseCapacity t ω) ↦ by linarith [(converseCapacity_mem_Icc t ω).2],
        measureReal_empty]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
      · rw [converseTailProb_zero, converseTailProb0_apply]; split_ifs <;> linarith
      · have hxk1 := conversePoint_succ_lt_one hε0 hε1 (mem_Icc.mpr ⟨by omega, hi⟩)
        have hnm : r ∉ converseInterval ε i := fun hm ↦ by linarith [(mem_converseInterval.mp hm).2]
        rw [converseTailProb_of_pos_idx (by omega)]
        simp only [show ¬ r ≤ 1 / 2 - ε by linarith, hnm, not_le.mpr hr1, ↓reduceIte]
lemma converseTailProb_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {i : ℕ} (hi : i ≤ converseEnvCount ε) (x : ℝ) :
    converseTailProb ε i x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← measureReal_le_converseCapacity hε0 hε1 hi 1 x]
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
lemma converseTailProb_bounds_of_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {v : ℝ} (hv : v ∈ converseInterval ε k) :
    0 < converseTailProb ε 0 v ∧ converseTailProb ε 0 v < converseTailProb ε k v ∧
      converseTailProb ε k v < 1 := by
  obtain ⟨hv_gt, _⟩ := mem_converseInterval.mp hv
  have hxk_ge := seven_twelfths_le_conversePoint hε0 hε1 (mem_Icc.mp hk).1
  have hxk1_lt := conversePoint_succ_lt_one hε0 hε1 hk
  have hθ0 : converseTailProb ε 0 v = (1 / 2 - ε) / v := by
    rw [converseTailProb_zero, converseTailProb0_apply]; split_ifs <;> linarith
  rw [hθ0, converseTailProb_of_mem hε0 hε1 (mem_Icc.mp hk).1 hv]
  exact ⟨div_pos (by linarith) (by linarith),
    div_lt_div_of_pos_left (by linarith) (by linarith) hv_gt,
    (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For `0 < ε ≤ 1 / 144`, `k ∈ {1, ..., K}`, and `v ∈ ℐ_k`, the Bernoulli KL divergence between
`F̃^0(v)` and `F̃^k(v)` satisfies `binaryKLDiv (F̃^0(v)) (F̃^k(v)) ≤ 56 ε^2`. -/
theorem binaryKLDiv_converseTailProb_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {v : ℝ} (hv : v ∈ converseInterval ε k) :
    InformationTheory.binaryKLDiv (converseTailProb ε 0 v) (converseTailProb ε k v) ≤
      56 * ε ^ 2 := by
  obtain ⟨hk1, _⟩ := mem_Icc.mp hk; obtain ⟨hv_gt, hv_le⟩ := mem_converseInterval.mp hv
  have hxk_ge := seven_twelfths_le_conversePoint hε0 hε1 hk1
  have hxk1_lt := conversePoint_succ_lt_one hε0 hε1 hk
  have hθ0_eq : converseTailProb ε 0 v = (1 / 2 - ε) / v := by
    rw [converseTailProb_zero, converseTailProb0_apply]; split_ifs <;> linarith
  have hθk_eq := converseTailProb_of_mem hε0 hε1 hk1 hv
  obtain ⟨hθ0_pos, hθ0_lt_θk, hθk_lt_1⟩ := converseTailProb_bounds_of_mem hε0 hε1 hk hv
  let a_kl : ℝ := (1 / 2 - ε) / conversePoint ε (k + 1); let θk := converseTailProb ε k v
  have ha_pos : 0 < a_kl := div_pos (by linarith) (by linarith)
  have ha_le_θ0 : a_kl ≤ converseTailProb ε 0 v := by
    dsimp [a_kl]; rw [hθ0_eq]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) hv_le
  have hθk_le : θk ≤ 6 / 7 := by dsimp [θk]; rw [hθk_eq, div_le_iff₀ (by linarith)]; linarith
  have hprod_eq : conversePoint ε (k + 1) * (1 / 2 - ε) = conversePoint ε k * (1 / 2 + ε) := by
    rw [conversePoint_succ ε hk1, mul_assoc, add_mul, one_mul,
      div_mul_cancel₀ _ (by linarith : (1 : ℝ) / 2 - ε ≠ 0)]; ring
  have hdiff : θk - a_kl = 2 * ε / conversePoint ε (k + 1) := by
    have hθk_alt : θk = (1 / 2 + ε) / conversePoint ε (k + 1) := by
      dsimp [θk]; rw [hθk_eq, div_eq_div_iff (by linarith) (by linarith)]; linarith
    dsimp [a_kl]; rw [hθk_alt]; ring
  have hcancel : (conversePoint ε (k + 1)) ^ 2 * (2 * a_kl) =
      (1 - 2 * ε) * conversePoint ε (k + 1) := by
    dsimp [a_kl]; rw [← mul_div_assoc, ← mul_div_assoc,
      div_eq_iff (by linarith : conversePoint ε (k + 1) ≠ 0)]; ring
  have hden_ge : 71 / 864 ≤ (conversePoint ε (k + 1)) ^ 2 * (2 * a_kl * (1 - θk)) :=
    calc (71 : ℝ) / 864 = (71 / 72) * (7 / 12) * (1 / 7) := by norm_num
      _ ≤ (1 - 2 * ε) * conversePoint ε (k + 1) * (1 - θk) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
            (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
      _ = (conversePoint ε (k + 1)) ^ 2 * (2 * a_kl * (1 - θk)) := by
          linear_combination -((1 - θk) * hcancel)
  refine (binaryKLDiv_antitoneOn_Icc_left (lt_trans hθ0_pos hθ0_lt_θk) hθk_lt_1
    ⟨ha_pos.le, ha_le_θ0.trans hθ0_lt_θk.le⟩ ⟨hθ0_pos.le, hθ0_lt_θk.le⟩ ha_le_θ0).trans
    ((binaryKLDiv_le_sq_div_two_mul ha_pos (ha_le_θ0.trans hθ0_lt_θk.le) hθk_lt_1).trans ?_)
  have hx_pos : 0 < conversePoint ε (k + 1) := by linarith
  have h1θk_pos : 0 < 1 - θk := by linarith
  rw [hdiff, div_pow, div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hden_ge (sq_nonneg ε)]

/-! ### Finite-prefix projection and step factorization on `ConverseSampleSpace` -/

/-- Finite-prefix projection `(ω(1), ..., ω(n))` of a sample path on `ConverseSampleSpace`. -/
def conversePrefix (n : ℕ) (ω : ConverseSampleSpace) : Icc 1 n → Bool × ℝ := fun s ↦ ω s.1
@[simp] lemma conversePrefix_apply (n : ℕ) (ω : ConverseSampleSpace) (s : Icc 1 n) :
    conversePrefix n ω s = ω s.1 := by rfl
lemma measurable_conversePrefix (n : ℕ) : Measurable (conversePrefix n) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply s.1
private lemma converseEnvMeasure_prefix_step_set (ε : ℝ) (i n : ℕ)
    {S : Set (Icc 1 n → Bool × ℝ)} (hS : MeasurableSet S) (a : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (converseEnvMeasure ε i).real
        {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ converseCapacity (n + 1) ω ∈ U} =
      (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S} * (1 / 2) *
        (converseEnvMeasure ε i).real {ω | converseCapacity (n + 1) ω ∈ U} := by
  have hall := iIndepFun_infinitePi (P := fun _ : ℕ ↦ converseSlotMeasure ε i)
    (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Icc 1 n) ({n + 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, mem_Icc]; omega
  have hind : IndepFun (conversePrefix n) (fun ω : ConverseSampleSpace ↦ ω (n + 1))
      (converseEnvMeasure ε i) := (hall.indepFun_finset (Icc 1 n) ({n + 1} : Finset ℕ) hdisj
    (fun t ↦ measurable_pi_apply t)).comp measurable_id
    (measurable_pi_apply (⟨n + 1, mem_singleton_self _⟩ : ({n + 1} : Finset ℕ)))
  let V : Set ℝ := (fun c : ℝ ↦ max 0 (min 1 c)) ⁻¹' U
  have hV : MeasurableSet V :=
    hU.preimage (measurable_const.max (measurable_const.min measurable_id))
  have hm := indepFun_iff_measure_inter_preimage_eq_mul.mp hind S (({a} : Set Bool) ×ˢ V) hS
    ((measurableSet_singleton a).prod hV)
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ converseSlotMeasure ε i) (n + 1)
  have hmp_snd := (measurePreserving_snd (μ := fairBoolMeasure)).comp hmp
  have hslot : (converseEnvMeasure ε i)
      ((fun ω : ConverseSampleSpace ↦ ω (n + 1)) ⁻¹' (({a} : Set Bool) ×ˢ V)) =
      (2 : ℝ≥0∞)⁻¹ * (converseEnvMeasure ε i) {ω | converseCapacity (n + 1) ω ∈ U} := by
    change (Measure.infinitePi fun _ ↦ converseSlotMeasure ε i)
      (Function.eval (n + 1) ⁻¹' (({a} : Set Bool) ×ˢ V)) = _
    rw [hmp.measure_preimage ((measurableSet_singleton a).prod hV).nullMeasurableSet]
    unfold converseSlotMeasure; rw [Measure.prod_prod, fairBoolMeasure_singleton a,
      ← hmp_snd.measure_preimage hV.nullMeasurableSet]; rfl
  change (converseEnvMeasure ε i).real
    (conversePrefix n ⁻¹' S ∩ (fun ω ↦ ω (n + 1)) ⁻¹' (({a} : Set Bool) ×ˢ V)) = _
  rw [Measure.real, hm, hslot, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S} *
    ((2 : ℝ≥0∞)⁻¹.toReal * (converseEnvMeasure ε i).real {ω | converseCapacity (n + 1) ω ∈ U}) = _
  simp [mul_assoc]
lemma converseEnvMeasure_prefix_arrival_eq (ε : ℝ) (i n : ℕ)
    {S : Set (Icc 1 n → Bool × ℝ)} (hS : MeasurableSet S) (a : Bool) :
    (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a} =
      (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S} * (1 / 2) := by
  simpa using converseEnvMeasure_prefix_step_set ε i n hS a MeasurableSet.univ
lemma converseEnvMeasure_prefix_step_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {i : ℕ} (hi : i ≤ converseEnvCount ε) (n : ℕ)
    {S : Set (Icc 1 n → Bool × ℝ)} (hS : MeasurableSet S) (a : Bool) (v : ℝ) :
    (converseEnvMeasure ε i).real
        {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ v ≤ converseCapacity (n + 1) ω} =
      (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S} * (1 / 2) *
        converseTailProb ε i v := by
  rw [← measureReal_le_converseCapacity hε0 hε1 hi (n + 1) v]
  exact converseEnvMeasure_prefix_step_set ε i n hS a measurableSet_Ici
lemma converseEnvMeasure_prefix_step_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {i : ℕ} (hi : i ≤ converseEnvCount ε) (n : ℕ)
    {S : Set (Icc 1 n → Bool × ℝ)} (hS : MeasurableSet S) (a : Bool) (v : ℝ) :
    (converseEnvMeasure ε i).real
        {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ converseCapacity (n + 1) ω < v} =
      (converseEnvMeasure ε i).real {ω | conversePrefix n ω ∈ S} * (1 / 2) *
        (1 - converseTailProb ε i v) := by
  have hcompl : {ω : ConverseSampleSpace | converseCapacity (n + 1) ω < v} =
      {ω | v ≤ converseCapacity (n + 1) ω}ᶜ := by ext ω; exact (not_le (α := ℝ)).symm
  rw [← show (converseEnvMeasure ε i).real {ω | converseCapacity (n + 1) ω < v} =
      1 - converseTailProb ε i v by
    rw [hcompl, measureReal_compl (measurableSet_le measurable_const
      (measurable_converseCapacity _)), probReal_univ,
      measureReal_le_converseCapacity hε0 hε1 hi (n + 1) v]]
  exact converseEnvMeasure_prefix_step_set ε i n hS a measurableSet_Iio

/-! ### Mean service functions, maximization at `x_{k+1}`, and capacity slack -/

/-- Piecewise formula for the mean service function `g_0(x) = x ℙ^0(C(1) ≥ x)` on `[0, 1]`. -/
theorem meanService_converseEnvMeasure_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    meanService (converseEnvMeasure ε 0) converseCapacity x =
      if x ≤ 1 / 2 - ε then x else 1 / 2 - ε := by
  rw [meanService_def, measureReal_le_converseCapacity hε0 hε1 (Nat.zero_le _) 1 x,
    converseTailProb_zero, converseTailProb0_apply]
  simp only [hx.2, ↓reduceIte]; split_ifs with h1
  · ring
  · have hx0 : 0 < x := by linarith
    field_simp

/-- Piecewise formula for the mean service function `g_k(x) = x ℙ^k(C(1) ≥ x)` on `[0, 1]` for
`k ∈ {1, ..., K}`. -/
theorem meanService_converseEnvMeasure_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    meanService (converseEnvMeasure ε k) converseCapacity x =
      if x ≤ 1 / 2 - ε then x
      else if x ∈ converseInterval ε k then x * (1 / 2 - ε) / conversePoint ε k
      else 1 / 2 - ε := by
  obtain ⟨_, hk2⟩ := mem_Icc.mp hk
  rw [meanService_def, measureReal_le_converseCapacity hε0 hε1 hk2 1 x,
    converseTailProb_of_pos_idx (by omega)]; simp only [hx.2, ↓reduceIte]; split_ifs with h1 h2
  · ring
  · ring
  · have hx0 : 0 < x := by linarith
    field_simp
lemma measurable_meanService_converseEnvMeasure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {Ω : Type*} [MeasurableSpace Ω]
    {V : Ω → ℝ} (hV_meas : Measurable V) (hV_mem : ∀ ω, V ω ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun ω ↦ meanService (converseEnvMeasure ε k) converseCapacity (V ω)) := by
  rw [show (fun ω ↦ meanService (converseEnvMeasure ε k) converseCapacity (V ω)) =
      fun ω ↦ if V ω ≤ 1 / 2 - ε then V ω
        else if V ω ∈ converseInterval ε k then V ω * (1 / 2 - ε) / conversePoint ε k
        else 1 / 2 - ε from funext fun ω ↦ meanService_converseEnvMeasure_eq hε0 hε1 hk (hV_mem ω)]
  exact Measurable.ite (measurableSet_le hV_meas measurable_const) hV_meas
    (Measurable.ite (by simp only [converseInterval_def]; exact measurableSet_Ioc.preimage hV_meas)
      ((hV_meas.mul_const _).div_const _) measurable_const)
lemma meanService_converseEnvMeasure_le_of_notMem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hnot : x ∉ converseInterval ε k) :
    meanService (converseEnvMeasure ε k) converseCapacity x ≤ 1 / 2 - ε := by
  rw [meanService_converseEnvMeasure_eq hε0 hε1 hk hx]; simp only [hnot, ↓reduceIte]
  split_ifs with h1 <;> [exact h1; exact le_rfl]
private lemma conversePoint_succ_mem_Icc_and_interval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    conversePoint ε (k + 1) ∈ Set.Icc (0 : ℝ) 1 ∧
      conversePoint ε (k + 1) ∈ converseInterval ε k ∧ 7 / 12 ≤ conversePoint ε k := by
  obtain ⟨hk1, _⟩ := mem_Icc.mp hk; have hge := seven_twelfths_le_conversePoint hε0 hε1 hk1
  have hlt := two_mul_lt_converseInterval_width hε0 hε1 hk1
  exact ⟨⟨by linarith, (conversePoint_succ_lt_one hε0 hε1 hk).le⟩,
    mem_converseInterval.mpr ⟨by linarith, le_rfl⟩, hge⟩

/-- For `0 < ε ≤ 1 / 144` and `k ∈ {1, ..., K}`, `g_k(x_{k+1}) = 1 / 2 + ε`. -/
theorem meanService_conversePoint_succ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    meanService (converseEnvMeasure ε k) converseCapacity (conversePoint ε (k + 1)) =
      1 / 2 + ε := by
  obtain ⟨hx_mem, hx_int, hxk_ge⟩ := conversePoint_succ_mem_Icc_and_interval hε0 hε1 hk
  have hlt := (mem_converseInterval.mp hx_int).1
  rw [meanService_converseEnvMeasure_eq hε0 hε1 hk hx_mem]
  simp only [show ¬ conversePoint ε (k + 1) ≤ 1 / 2 - ε by linarith, hx_int, ↓reduceIte]
  rw [conversePoint_succ ε (mem_Icc.mp hk).1, mul_assoc,
    mul_div_cancel_left₀ _ (by linarith : conversePoint ε k ≠ 0), add_mul, one_mul,
    div_mul_cancel₀ _ (by linarith : (1 : ℝ) / 2 - ε ≠ 0)]; ring

/-- For `0 < ε ≤ 1 / 144` and `k ∈ {1, ..., K}`, `g_k(x) ≤ 1 / 2 + ε` for all `x ∈ [0, 1]`. -/
theorem meanService_converseEnvMeasure_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    meanService (converseEnvMeasure ε k) converseCapacity x ≤ 1 / 2 + ε := by
  by_cases hmem : x ∈ converseInterval ε k
  · obtain ⟨hxk1_mem, hxk1_int, hxk_ge⟩ := conversePoint_succ_mem_Icc_and_interval hε0 hε1 hk
    obtain ⟨hx_gt, hx_le⟩ := mem_converseInterval.mp hmem
    rw [meanService_converseEnvMeasure_eq hε0 hε1 hk hx,
      ← meanService_conversePoint_succ hε0 hε1 hk,
      meanService_converseEnvMeasure_eq hε0 hε1 hk hxk1_mem]
    simp only [show ¬ x ≤ 1 / 2 - ε by linarith, hmem,
      show ¬ conversePoint ε (k + 1) ≤ 1 / 2 - ε by linarith, hxk1_int, ↓reduceIte]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx_le (by linarith)) (by linarith)
  · linarith [meanService_converseEnvMeasure_le_of_notMem hε0 hε1 hk hx hmem]

/-- Every converse environment `k ∈ {1, ..., K}` (for `0 < ε ≤ 1 / 144`) satisfies the standing
capacity-slack assumption with slack `ε` and optimal rate `r* = x_{k+1} ∈ [0, 1]`. -/
theorem hasCapacitySlack_converseEnvMeasure {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    HasCapacitySlack (converseEnvMeasure ε k) converseArrival converseCapacity ε := by
  obtain ⟨hrStar_mem, _, _⟩ := conversePoint_succ_mem_Icc_and_interval hε0 hε1 hk
  rw [hasCapacitySlack_iff]; refine ⟨hε0, conversePoint ε (k + 1), hrStar_mem, fun r hr ↦ ?_, ?_⟩
  · rw [meanService_conversePoint_succ hε0 hε1 hk]
    exact meanService_converseEnvMeasure_le hε0 hε1 hk hr
  · rw [arrivalRate_converseEnvMeasure, meanService_conversePoint_succ hε0 hε1 hk]; linarith

end Papers.arxiv_2512_12016

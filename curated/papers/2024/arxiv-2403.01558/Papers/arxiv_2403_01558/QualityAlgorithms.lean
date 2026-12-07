module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Lampiris, Giuseppe Caire,
   "Adapt or Wait: Quality Adaptation for Cache-aided Channels", arXiv:2403.01558 (v1),
   https://arxiv.org/abs/2403.01558. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01558.Defs
public import Papers.arxiv_2403_01558.MainResults

public section

namespace Papers.arxiv_2403_01558

open Finset

/-!
# Quality Allocation Algorithms

This module formalizes Section V (`secAlgosQualityAllocation`) of:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1`.

Specifically, for any target delivery time `T_tar ≥ T_MAN` and integer cache replication `t < K`,
we formalize all three quality allocation algorithms and their analytical guarantees:
1. **Section V-A (Proportional Fairness Optimization, Equations (18)–(19) & Iterative Refinement)**:
   `propFairCandidate`, `propFairMultiplier`, `propFairProfile`, feasibility
   (`propFairProfile_feasible`), multiplier optimality (`propFairMultiplier_optimal`),
   single-step water-filling refinement (`propFairWaterfillStep`, `propFairWaterfillStep_ge`,
   `propFairWaterfillStep_feasible`), and `K`-step iterated water-filling (`propFairWaterfillIter`,
   `propFairWaterfillIter_feasible`, `propFairWaterfillIter_optimal_quality`,
   `propFairWaterfillIter_optimal_multiplier`).
2. **Section V-B (Max-Min Optimization for General `T_tar`, Equations (20)–(21))**:
   `maxMinGeneralScalar`, `maxMinGeneralProfile`, feasibility
   (`maxMinGeneralProfile_feasible`), and worst-user optimality (`maxMinGeneralProfile_optimal`).
3. **Section V-C (Sum-Quality Maximization, Equations (22)–(27))**:
   greedy layer-by-layer quality allocation `sumQualityProfile`, baseline domination
   (`sumQualityProfile_ge_alpha`), feasibility (`sumQualityProfile_feasible`), componentwise
   domination over max-min (`maxMin_le_sumQuality`), and global sum-quality optimality among all
   feasible quality profiles (`sumQualityProfile_optimal`).
-/

/-! ## Shared Combinatorial Helper Lemmas -/

/-- Real-cast shifted Hockey-stick sum `∑_{j < m} choose (K - m + j) t` for `m ≤ K`. -/
private theorem sum_choose_shifted_cast {K m : ℕ} (hm : m ≤ K) (t : ℕ) :
    ∑ j ∈ Finset.range m, (Nat.choose (K - m + j) t : ℝ) =
      (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - m) (t + 1) : ℝ) := by
  have hnat := hockeyStick_shifted hm t
  have hle : Nat.choose (K - m) (t + 1) ≤ Nat.choose K (t + 1) :=
    Nat.choose_le_choose (t + 1) (by omega)
  have hcast : ((∑ j ∈ Finset.range m, Nat.choose (K - m + j) t : ℕ) : ℝ) =
      ((Nat.choose K (t + 1) - Nat.choose (K - m) (t + 1) : ℕ) : ℝ) :=
    congrArg (fun n : ℕ => (n : ℝ)) hnat
  push_cast [Nat.cast_sub hle] at hcast
  exact hcast

/-- Upper bound on cumulative load when every prefix quality is at most `B`. -/
private theorem cumulLoad_le_of_bound {K t : ℕ} (Q : QualityProfile K) (u : Fin K)
    {B : ℝ} (hQB : ∀ j ∈ Finset.range (u.1 + 1), qualityAt Q j ≤ B) :
    cumulLoad K t Q u ≤
      B * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) := by
  rw [cumulLoad_def]
  calc
    ∑ j ∈ Finset.range (u.1 + 1),
        qualityAt Q j * (Nat.choose (K - (u.1 + 1) + j) t : ℝ)
      ≤ ∑ j ∈ Finset.range (u.1 + 1), B * (Nat.choose (K - (u.1 + 1) + j) t : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_right (hQB j hj) (Nat.cast_nonneg _)
    _ = B * ∑ j ∈ Finset.range (u.1 + 1), (Nat.choose (K - (u.1 + 1) + j) t : ℝ) := by
        rw [Finset.mul_sum]
    _ = B * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) := by
        rw [sum_choose_shifted_cast (by omega) t]

private theorem baselineQuality_isPositive {K : ℕ} (ch : ChannelParams K) :
    IsPositiveQuality (baselineQuality ch) := by
  intro j
  rw [baselineQuality_Q]
  exact ch.α_pos j

/-! ## Section V-A: Proportional Fairness Optimization (Equations (18)–(19)) -/

/-- Per-constraint proportional fairness scaling candidate `β_k` for user `k`
(Section V-A, Equations (18)–(19)). -/
@[nolint defsWithUnderscore]
noncomputable def propFairCandidate (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (k : Fin K) : ℝ :=
  (ch.α k * T_tar * (Nat.choose K t : ℝ)) / cumulLoad K t (baselineQuality ch) k

theorem propFairCandidate_def (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) (k : Fin K) :
    propFairCandidate K t ch T_tar k =
      (ch.α k * T_tar * (Nat.choose K t : ℝ)) / cumulLoad K t (baselineQuality ch) k := by
  unfold propFairCandidate
  rfl

/-- Proportional fairness multiplier `β = min_k β_k` (Section V-A, Equations (18)–(19)). -/
@[nolint defsWithUnderscore]
noncomputable def propFairMultiplier (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (propFairCandidate K t ch T_tar)

theorem propFairMultiplier_def (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K] :
    propFairMultiplier K t ch T_tar =
      Finset.inf' Finset.univ Finset.univ_nonempty (propFairCandidate K t ch T_tar) := by
  unfold propFairMultiplier
  rfl

/-- By Corollary 2 (`corollary_alpha_guarantee`), `β = 1` is always feasible whenever
`T_tar ≥ T_MAN`, so `1 ≤ propFairMultiplier K t ch T_tar`. -/
theorem one_le_propFairMultiplier {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    1 ≤ propFairMultiplier K t ch T_tar := by
  rw [propFairMultiplier_def, Finset.le_inf'_iff]
  intro k _
  rw [propFairCandidate_def]
  have hpos : 0 < cumulLoad K t (baselineQuality ch) k :=
    cumulLoad_pos ht (baselineQuality_isPositive ch) k
  rw [le_div_iff₀ hpos, one_mul]
  have hbase := (deliveryTime_le_iff.mp (le_trans (corollary_alpha_guarantee ht ch) hT)) k
  have hden : 0 < ch.α k * (Nat.choose K t : ℝ) :=
    mul_pos (ch.α_pos k) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hmul := (div_le_iff₀ hden).mp hbase
  linarith

/-- Proportionally fair quality profile `Q_k = min {β · α_k, 1}` (Section V-A,
Equations (18)–(19)). -/
@[nolint defsWithUnderscore]
noncomputable def propFairProfile (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K]
    (ht : t < K) (hT : tMAN K t ≤ T_tar) : QualityProfile K :=
  scaledFairQuality ch (propFairMultiplier K t ch T_tar)
    (le_trans zero_le_one (one_le_propFairMultiplier ht ch hT))

@[simp]
theorem propFairProfile_Q (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K]
    (ht : t < K) (hT : tMAN K t ≤ T_tar) (k : Fin K) :
    (propFairProfile K t ch T_tar ht hT).Q k =
      min (propFairMultiplier K t ch T_tar * ch.α k) 1 := by
  unfold propFairProfile
  rw [scaledFairQuality_Q]

/-- **Section V-A Feasibility**: `propFairProfile` satisfies the target delivery time constraint
`deliveryTime K t ch (propFairProfile K t ch T_tar ht hT) ≤ T_tar`. -/
theorem propFairProfile_feasible {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    deliveryTime K t ch (propFairProfile K t ch T_tar ht hT) ≤ T_tar := by
  rw [deliveryTime_le_iff]
  intro w
  let β := propFairMultiplier K t ch T_tar
  have hβ_nonneg : 0 ≤ β := le_trans zero_le_one (one_le_propFairMultiplier ht ch hT)
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hαw_pos : 0 < ch.α w := ch.α_pos w
  have hload : cumulLoad K t (propFairProfile K t ch T_tar ht hT) w ≤
      β * cumulLoad K t (baselineQuality ch) w := by
    rw [cumulLoad_def, cumulLoad_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt _ (by omega), qualityAt_of_lt _ (by omega),
      propFairProfile_Q, baselineQuality_Q]
    have hmin : min (β * ch.α ⟨j, by omega⟩) 1 ≤ β * ch.α ⟨j, by omega⟩ := min_le_left _ _
    calc
      min (β * ch.α ⟨j, by omega⟩) 1 * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)
        ≤ (β * ch.α ⟨j, by omega⟩) * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) :=
          mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)
      _ = β * (ch.α ⟨j, by omega⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)) := by ring
  have hβ_le : β ≤ propFairCandidate K t ch T_tar w := by
    dsimp [β]
    rw [propFairMultiplier_def]
    exact Finset.inf'_le (propFairCandidate K t ch T_tar) (Finset.mem_univ w)
  have hpos_load : 0 < cumulLoad K t (baselineQuality ch) w :=
    cumulLoad_pos ht (baselineQuality_isPositive ch) w
  rw [propFairCandidate_def] at hβ_le
  have hmul : β * cumulLoad K t (baselineQuality ch) w ≤
      ch.α w * T_tar * (Nat.choose K t : ℝ) := (le_div_iff₀ hpos_load).mp hβ_le
  rw [div_le_iff₀ (mul_pos hαw_pos hCt_pos)]
  have hcomm : T_tar * (ch.α w * (Nat.choose K t : ℝ)) =
      ch.α w * T_tar * (Nat.choose K t : ℝ) := by ring
  linarith

/-- **Section V-A Multiplier Optimality**: Among all feasible unsaturated proportional scaling
factors `β ≥ 0` (`∀ k, β * α_k ≤ 1`), `propFairMultiplier K t ch T_tar` is maximal. -/
theorem propFairMultiplier_optimal {K t : ℕ} (ht : t < K) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] {β : ℝ} (hβ : 0 ≤ β)
    (hfeas : deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ T_tar)
    (hunsat : ∀ k : Fin K, β * ch.α k ≤ 1) :
    β ≤ propFairMultiplier K t ch T_tar := by
  rw [propFairMultiplier_def, Finset.le_inf'_iff]
  intro w _
  rw [propFairCandidate_def]
  have hpos_load : 0 < cumulLoad K t (baselineQuality ch) w :=
    cumulLoad_pos ht (baselineQuality_isPositive ch) w
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [le_div_iff₀ hpos_load]
  have hload_eq : cumulLoad K t (scaledFairQuality ch β hβ) w =
      β * cumulLoad K t (baselineQuality ch) w := by
    rw [cumulLoad_def, cumulLoad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt _ (by omega), qualityAt_of_lt _ (by omega),
      scaledFairQuality_Q, baselineQuality_Q, min_eq_left (hunsat ⟨j, by omega⟩)]
    ring
  have hw := (deliveryTime_le_iff.mp hfeas) w
  rw [hload_eq, div_le_iff₀ (mul_pos (ch.α_pos w) hCt_pos)] at hw
  linarith

/-! ## Section V-A (Note): Iterative Water-Filling Refinement -/

/-- Cumulative load contributed by already saturated users (`Q_prev.Q j = 1`) in prefix `[w]`. -/
private noncomputable def waterfillSatLoad (K t : ℕ) (Q_prev : QualityProfile K)
    (w : Fin K) : ℝ :=
  ∑ j ∈ Finset.range (w.1 + 1),
    if hj : j < K then
      if Q_prev.Q ⟨j, hj⟩ = 1 then (Nat.choose (K - (w.1 + 1) + j) t : ℝ) else 0
    else 0

/-- Baseline cumulative load contributed by unsaturated users (`Q_prev.Q j < 1`) in prefix `[w]`. -/
private noncomputable def waterfillUnsatLoad (K t : ℕ) (ch : ChannelParams K)
    (Q_prev : QualityProfile K) (w : Fin K) : ℝ :=
  ∑ j ∈ Finset.range (w.1 + 1),
    if hj : j < K then
      if Q_prev.Q ⟨j, hj⟩ < 1 then
        ch.α ⟨j, hj⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)
      else 0
    else 0

private theorem waterfillSatLoad_nonneg (K t : ℕ) (Q_prev : QualityProfile K) (w : Fin K) :
    0 ≤ waterfillSatLoad K t Q_prev w := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl
  · exact le_rfl

private theorem waterfillUnsatLoad_nonneg (K t : ℕ) (ch : ChannelParams K)
    (Q_prev : QualityProfile K) (w : Fin K) :
    0 ≤ waterfillUnsatLoad K t ch Q_prev w := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (le_of_lt (ch.α_pos _)) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

/-- Residual proportional-fairness multiplier candidate at prefix `w` after freezing saturated
users at `1` (Section V-A, Note). -/
private noncomputable def waterfillCandidate (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) (w : Fin K) : ℝ :=
  (ch.α w * T_tar * (Nat.choose K t : ℝ) - waterfillSatLoad K t Q_prev w) /
    waterfillUnsatLoad K t ch Q_prev w

/-- Active constraint set of prefixes `w` with strictly positive unsaturated load weight. -/
private noncomputable def waterfillActiveSet (K t : ℕ) (ch : ChannelParams K)
    (Q_prev : QualityProfile K) : Finset (Fin K) :=
  Finset.univ.filter fun w : Fin K => 0 < waterfillUnsatLoad K t ch Q_prev w

/-- Updated scaling multiplier `β` in one iterative water-filling refinement step
(Section V-A, Note). -/
@[nolint defsWithUnderscore]
noncomputable def propFairWaterfillMultiplier (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) : ℝ :=
  if hS : (waterfillActiveSet K t ch Q_prev).Nonempty then
    max 0 ((waterfillActiveSet K t ch Q_prev).inf' hS
      (waterfillCandidate K t ch T_tar Q_prev))
  else 1

private theorem propFairWaterfillMultiplier_nonneg (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) :
    0 ≤ propFairWaterfillMultiplier K t ch T_tar Q_prev := by
  rw [propFairWaterfillMultiplier]
  split_ifs
  · exact le_max_left _ _
  · exact zero_le_one

/-- One iterative water-filling refinement step from the Note in Section V-A: users already
saturated at `Q_prev.Q k = 1` remain frozen at `1`, while unsaturated users are re-scaled to
`max (Q_prev.Q k) (min (β_new * α_k) 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def propFairWaterfillStep (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) : QualityProfile K where
  Q k :=
    max (Q_prev.Q k)
      (min (propFairWaterfillMultiplier K t ch T_tar Q_prev * ch.α k) 1)
  Q_nonneg k := le_max_of_le_left (Q_prev.Q_nonneg k)
  Q_le_one k := max_le (Q_prev.Q_le_one k) (min_le_right _ _)
  Q_mono _ _ hk :=
    max_le_max (Q_prev.Q_mono hk)
      (min_le_min
        (mul_le_mul_of_nonneg_left (ch.α_mono hk)
          (propFairWaterfillMultiplier_nonneg K t ch T_tar Q_prev))
        le_rfl)

theorem propFairWaterfillStep_Q (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) (k : Fin K) :
    (propFairWaterfillStep K t ch T_tar Q_prev).Q k =
      max (Q_prev.Q k)
        (min (propFairWaterfillMultiplier K t ch T_tar Q_prev * ch.α k) 1) := by
  unfold propFairWaterfillStep
  exact show max (Q_prev.Q k) _ = _ from rfl

/-- **Section V-A (Note) Monotonicity**: One water-filling refinement step never decreases any
user's quality (`Q_prev.Q k ≤ (propFairWaterfillStep ... Q_prev).Q k`). -/
theorem propFairWaterfillStep_ge (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (Q_prev : QualityProfile K) (k : Fin K) :
    Q_prev.Q k ≤ (propFairWaterfillStep K t ch T_tar Q_prev).Q k := by
  rw [propFairWaterfillStep_Q]
  exact le_max_left _ _

/-- **Section V-A (Note) Feasibility**: Starting from any feasible profile `Q_prev` whose
unsaturated users satisfy `Q_prev.Q k ≤ β * α_k`, one water-filling refinement step preserves
feasibility (`deliveryTime ≤ T_tar`). -/
theorem propFairWaterfillStep_feasible {K t : ℕ} (ht : t < K) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] (Q_prev : QualityProfile K) (hPrev : deliveryTime K t ch Q_prev ≤ T_tar)
    {β_prev : ℝ} (hprop : ∀ k : Fin K, Q_prev.Q k < 1 → Q_prev.Q k = β_prev * ch.α k) :
    deliveryTime K t ch (propFairWaterfillStep K t ch T_tar Q_prev) ≤ T_tar := by
  rw [deliveryTime_le_iff]
  intro w
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hαw_pos : 0 < ch.α w := ch.α_pos w
  rw [div_le_iff₀ (mul_pos hαw_pos hCt_pos)]
  have hw_prev := (deliveryTime_le_iff.mp hPrev) w
  rw [div_le_iff₀ (mul_pos hαw_pos hCt_pos)] at hw_prev
  by_cases hact : 0 < waterfillUnsatLoad K t ch Q_prev w
  · let β := propFairWaterfillMultiplier K t ch T_tar Q_prev
    have hmem : w ∈ waterfillActiveSet K t ch Q_prev :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hact⟩
    have hS : (waterfillActiveSet K t ch Q_prev).Nonempty := ⟨w, hmem⟩
    have hβ_eq : β = max 0 ((waterfillActiveSet K t ch Q_prev).inf' hS
        (waterfillCandidate K t ch T_tar Q_prev)) := dite_eq_left hS
    have hβ_prev_le : β_prev ≤ β := by
      rw [hβ_eq]
      refine le_max_of_le_right ?_
      rw [Finset.le_inf'_iff]
      intro u hu
      have hu_pos : 0 < waterfillUnsatLoad K t ch Q_prev u :=
        (Finset.mem_filter.mp hu).2
      rw [waterfillCandidate, le_div_iff₀ hu_pos]
      have hdecomp_u : cumulLoad K t Q_prev u =
          waterfillSatLoad K t Q_prev u + β_prev * waterfillUnsatLoad K t ch Q_prev u := by
        rw [cumulLoad_def, waterfillSatLoad, waterfillUnsatLoad, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [qualityAt_of_lt Q_prev (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
        split_ifs with h1 h2 h2
        · exfalso; linarith
        · rw [h1, one_mul, mul_zero, add_zero]
        · rw [zero_add, hprop ⟨j, by omega⟩ h2]
          ring
        · have hlt' : Q_prev.Q ⟨j, by omega⟩ < 1 := lt_of_le_of_ne (Q_prev.Q_le_one _) h1
          exact absurd hlt' h2
      have hu_feas := (deliveryTime_le_iff.mp hPrev) u
      rw [div_le_iff₀ (mul_pos (ch.α_pos u) hCt_pos), hdecomp_u] at hu_feas
      have hcomm_u : T_tar * (ch.α u * (Nat.choose K t : ℝ)) =
          ch.α u * T_tar * (Nat.choose K t : ℝ) := by ring
      linarith
    have hdecomp : cumulLoad K t (propFairWaterfillStep K t ch T_tar Q_prev) w ≤
        waterfillSatLoad K t Q_prev w + β * waterfillUnsatLoad K t ch Q_prev w := by
      rw [cumulLoad_def, waterfillSatLoad, waterfillUnsatLoad, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega), propFairWaterfillStep_Q,
        dite_eq_left (by omega), dite_eq_left (by omega)]
      split_ifs with h1 h2 h2
      · exfalso; linarith
      · rw [h1, max_eq_left (min_le_right _ _), one_mul, mul_zero, add_zero]
      · rw [zero_add]
        have hq_le : max (Q_prev.Q ⟨j, by omega⟩) (min (β * ch.α ⟨j, by omega⟩) 1) ≤
            β * ch.α ⟨j, by omega⟩ := by
          refine max_le ?_ (min_le_left _ _)
          exact le_trans (le_of_eq (hprop ⟨j, by omega⟩ h2))
            (mul_le_mul_of_nonneg_right hβ_prev_le (le_of_lt (ch.α_pos _)))
        calc
          max (Q_prev.Q ⟨j, by omega⟩) (min (β * ch.α ⟨j, by omega⟩) 1) *
              (Nat.choose (K - (w.1 + 1) + j) t : ℝ)
            ≤ (β * ch.α ⟨j, by omega⟩) * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) :=
              mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _)
          _ = β * (ch.α ⟨j, by omega⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)) := by ring
      · have hlt' : Q_prev.Q ⟨j, by omega⟩ < 1 := lt_of_le_of_ne (Q_prev.Q_le_one _) h1
        exact absurd hlt' h2
    have hcand_nonneg : 0 ≤ waterfillCandidate K t ch T_tar Q_prev w := by
      rw [waterfillCandidate]
      refine div_nonneg ?_ (le_of_lt hact)
      have hsat_le : waterfillSatLoad K t Q_prev w ≤ cumulLoad K t Q_prev w := by
        rw [waterfillSatLoad, cumulLoad_def]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [qualityAt_of_lt Q_prev (by omega), dite_eq_left (by omega)]
        split_ifs with h1
        · rw [h1, one_mul]
        · exact mul_nonneg (Q_prev.Q_nonneg _) (Nat.cast_nonneg _)
      have hcomm_w : T_tar * (ch.α w * (Nat.choose K t : ℝ)) =
          ch.α w * T_tar * (Nat.choose K t : ℝ) := by ring
      linarith
    have hinf_le : (waterfillActiveSet K t ch Q_prev).inf' hS
        (waterfillCandidate K t ch T_tar Q_prev) ≤ waterfillCandidate K t ch T_tar Q_prev w :=
      Finset.inf'_le _ hmem
    have hβ_le : β ≤ waterfillCandidate K t ch T_tar Q_prev w := by
      rw [hβ_eq]
      exact le_trans (max_le_max le_rfl hinf_le) (le_of_eq (max_eq_right hcand_nonneg))
    have hmul : β * waterfillUnsatLoad K t ch Q_prev w ≤
        ch.α w * T_tar * (Nat.choose K t : ℝ) - waterfillSatLoad K t Q_prev w :=
      (le_div_iff₀ hact).mp hβ_le
    have hcomm_w : T_tar * (ch.α w * (Nat.choose K t : ℝ)) =
        ch.α w * T_tar * (Nat.choose K t : ℝ) := by ring
    linarith
  · push Not at hact
    have hzero_unsat : waterfillUnsatLoad K t ch Q_prev w = 0 :=
      le_antisymm hact (waterfillUnsatLoad_nonneg K t ch Q_prev w)
    have hload_eq : cumulLoad K t (propFairWaterfillStep K t ch T_tar Q_prev) w =
        cumulLoad K t Q_prev w := by
      rw [cumulLoad_def, cumulLoad_def]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega), qualityAt_of_lt Q_prev (by omega), propFairWaterfillStep_Q]
      by_cases h1 : Q_prev.Q ⟨j, by omega⟩ = 1
      · rw [h1, max_eq_left (min_le_right _ _)]
      · have hlt : Q_prev.Q ⟨j, by omega⟩ < 1 := lt_of_le_of_ne (Q_prev.Q_le_one _) h1
        have hterm_zero :
            (if hj' : j < K then
              if Q_prev.Q ⟨j, hj'⟩ < 1 then
                ch.α ⟨j, hj'⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)
              else 0
            else 0) = 0 := by
          have hsum_nonneg : ∀ i ∈ Finset.range (w.1 + 1),
              0 ≤ (if hi : i < K then
                if Q_prev.Q ⟨i, hi⟩ < 1 then
                  ch.α ⟨i, hi⟩ * (Nat.choose (K - (w.1 + 1) + i) t : ℝ)
                else 0
              else 0) := by
            intro i _
            split_ifs
            · exact mul_nonneg (le_of_lt (ch.α_pos _)) (Nat.cast_nonneg _)
            · exact le_rfl
            · exact le_rfl
          exact (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hzero_unsat j
            (Finset.mem_range.mpr hj)
        rw [dite_eq_left (by omega), ite_eq_left hlt] at hterm_zero
        have hch_zero : (Nat.choose (K - (w.1 + 1) + j) t : ℝ) = 0 :=
          (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (ch.α_pos _))
        rw [hch_zero, mul_zero, mul_zero]
    rw [hload_eq]
    linarith

private noncomputable def propFairWaterfillProfileSeq (K t : ℕ) (ch : ChannelParams K)
    (T_tar : ℝ) [NeZero K] (ht : t < K) (hT : tMAN K t ≤ T_tar) : ℕ → QualityProfile K
  | 0 => propFairProfile K t ch T_tar ht hT
  | m + 1 =>
    propFairWaterfillStep K t ch T_tar (propFairWaterfillProfileSeq K t ch T_tar ht hT m)

private noncomputable def propFairWaterfillBetaSeq (K t : ℕ) (ch : ChannelParams K)
    (T_tar : ℝ) [NeZero K] (ht : t < K) (hT : tMAN K t ≤ T_tar) : ℕ → ℝ
  | 0 => propFairMultiplier K t ch T_tar
  | m + 1 =>
    let Qm := propFairWaterfillProfileSeq K t ch T_tar ht hT m
    if (waterfillActiveSet K t ch Qm).Nonempty then
      propFairWaterfillMultiplier K t ch T_tar Qm
    else
      propFairWaterfillBetaSeq K t ch T_tar ht hT m

private theorem waterfillActiveSet_empty_iff {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    (Q : QualityProfile K) :
    ¬ (waterfillActiveSet K t ch Q).Nonempty ↔ ∀ k : Fin K, Q.Q k = 1 := by
  constructor
  · intro hemp k
    by_contra hne
    have hlt : Q.Q k < 1 := lt_of_le_of_ne (Q.Q_le_one k) hne
    have hmem : k ∈ waterfillActiveSet K t ch Q := by
      rw [waterfillActiveSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rw [waterfillUnsatLoad]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨k.1, Finset.mem_range.mpr (by omega), ?_⟩
      · split_ifs
        · exact mul_nonneg (le_of_lt (ch.α_pos _)) (Nat.cast_nonneg _)
        · exact le_rfl
        · exact le_rfl
      · rw [dite_eq_left k.2, ite_eq_left hlt]
        have hidx : K - (k.1 + 1) + k.1 = K - 1 := by omega
        rw [hidx]
        exact mul_pos (ch.α_pos k) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    exact hemp ⟨k, hmem⟩
  · intro hall ⟨w, hw⟩
    rw [waterfillActiveSet, Finset.mem_filter] at hw
    have hzero : waterfillUnsatLoad K t ch Q w = 0 := by
      rw [waterfillUnsatLoad]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj hlt
      · exfalso
        linarith [hall ⟨j, hj⟩]
      · rfl
      · rfl
    linarith [hw.2]

private theorem propFairWaterfillSeq_invariants {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    ∀ m : ℕ,
      1 ≤ propFairWaterfillBetaSeq K t ch T_tar ht hT m ∧
        (∀ k : Fin K,
          (propFairWaterfillProfileSeq K t ch T_tar ht hT m).Q k =
            min (propFairWaterfillBetaSeq K t ch T_tar ht hT m * ch.α k) 1) ∧
        deliveryTime K t ch (propFairWaterfillProfileSeq K t ch T_tar ht hT m) ≤ T_tar := by
  intro m
  induction m with
  | zero =>
    refine ⟨one_le_propFairMultiplier ht ch hT, fun k => ?_, propFairProfile_feasible ht ch hT⟩
    exact propFairProfile_Q K t ch T_tar ht hT k
  | succ m ih =>
    obtain ⟨hβm, hQm, hfeasm⟩ := ih
    set Qm := propFairWaterfillProfileSeq K t ch T_tar ht hT m
    set βm := propFairWaterfillBetaSeq K t ch T_tar ht hT m
    have hprop_m : ∀ k : Fin K, Qm.Q k < 1 → Qm.Q k = βm * ch.α k := by
      intro k hk
      rw [hQm k] at hk ⊢
      exact min_eq_left (le_of_lt ((min_lt_iff.mp hk).resolve_right (lt_irrefl 1)))
    have hfeas_succ : deliveryTime K t ch (propFairWaterfillStep K t ch T_tar Qm) ≤ T_tar :=
      propFairWaterfillStep_feasible ht ch T_tar Qm hfeasm hprop_m
    by_cases hact : (waterfillActiveSet K t ch Qm).Nonempty
    · have hβ_eq : propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1) =
          propFairWaterfillMultiplier K t ch T_tar Qm := dite_eq_left hact
      have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hβ_le : βm ≤ propFairWaterfillMultiplier K t ch T_tar Qm := by
        rw [propFairWaterfillMultiplier, dite_eq_left hact]
        refine le_max_of_le_right ?_
        rw [Finset.le_inf'_iff]
        intro u hu
        have hu_pos : 0 < waterfillUnsatLoad K t ch Qm u := (Finset.mem_filter.mp hu).2
        rw [waterfillCandidate, le_div_iff₀ hu_pos]
        have hdecomp_u : cumulLoad K t Qm u =
            waterfillSatLoad K t Qm u + βm * waterfillUnsatLoad K t ch Qm u := by
          rw [cumulLoad_def, waterfillSatLoad, waterfillUnsatLoad, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [qualityAt_of_lt Qm (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          split_ifs with h1 h2 h2
          · exfalso; linarith
          · rw [h1, one_mul, mul_zero, add_zero]
          · rw [zero_add, hprop_m ⟨j, by omega⟩ h2]
            ring
          · exact absurd (lt_of_le_of_ne (Qm.Q_le_one _) h1) h2
        have hu_feas := (deliveryTime_le_iff.mp hfeasm) u
        rw [div_le_iff₀ (mul_pos (ch.α_pos u) hCt_pos), hdecomp_u] at hu_feas
        have hcomm_u : T_tar * (ch.α u * (Nat.choose K t : ℝ)) =
            ch.α u * T_tar * (Nat.choose K t : ℝ) := by ring
        linarith
      have hβ_succ : 1 ≤ propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1) := by
        rw [hβ_eq]
        exact le_trans hβm hβ_le
      refine ⟨hβ_succ, fun k => ?_, hfeas_succ⟩
      rw [propFairWaterfillProfileSeq, propFairWaterfillStep_Q, hQm k, hβ_eq]
      exact max_eq_right (min_le_min
        (mul_le_mul_of_nonneg_right hβ_le (le_of_lt (ch.α_pos k))) le_rfl)
    · have hβ_eq : propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1) = βm :=
        dite_eq_right hact
      have hall := (waterfillActiveSet_empty_iff ht ch Qm).mp hact
      refine ⟨by rw [hβ_eq]; exact hβm, fun k => ?_, hfeas_succ⟩
      rw [propFairWaterfillProfileSeq, propFairWaterfillStep_Q, hβ_eq, ← hQm k, hall k]
      exact max_eq_left (min_le_right _ _)

private theorem propFairWaterfillBetaSeq_mono_step {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] (m : ℕ) :
    propFairWaterfillBetaSeq K t ch T_tar ht hT m ≤
      propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1) := by
  obtain ⟨hβm, hQm, hfeasm⟩ := propFairWaterfillSeq_invariants ht ch hT m
  set Qm := propFairWaterfillProfileSeq K t ch T_tar ht hT m
  set βm := propFairWaterfillBetaSeq K t ch T_tar ht hT m
  have hprop_m : ∀ k : Fin K, Qm.Q k < 1 → Qm.Q k = βm * ch.α k := by
    intro k hk
    rw [hQm k] at hk ⊢
    exact min_eq_left (le_of_lt ((min_lt_iff.mp hk).resolve_right (lt_irrefl 1)))
  by_cases hact : (waterfillActiveSet K t ch Qm).Nonempty
  · change βm ≤ if (waterfillActiveSet K t ch Qm).Nonempty then
        propFairWaterfillMultiplier K t ch T_tar Qm else βm
    rw [ite_eq_left hact, propFairWaterfillMultiplier, dite_eq_left hact]
    refine le_max_of_le_right ?_
    rw [Finset.le_inf'_iff]
    intro u hu
    have hu_pos : 0 < waterfillUnsatLoad K t ch Qm u := (Finset.mem_filter.mp hu).2
    have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [waterfillCandidate, le_div_iff₀ hu_pos]
    have hdecomp_u : cumulLoad K t Qm u =
        waterfillSatLoad K t Qm u + βm * waterfillUnsatLoad K t ch Qm u := by
      rw [cumulLoad_def, waterfillSatLoad, waterfillUnsatLoad, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt Qm (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
      split_ifs with h1 h2 h2
      · exfalso; linarith
      · rw [h1, one_mul, mul_zero, add_zero]
      · rw [zero_add, hprop_m ⟨j, by omega⟩ h2]
        ring
      · exact absurd (lt_of_le_of_ne (Qm.Q_le_one _) h1) h2
    have hu_feas := (deliveryTime_le_iff.mp hfeasm) u
    rw [div_le_iff₀ (mul_pos (ch.α_pos u) hCt_pos), hdecomp_u] at hu_feas
    have hcomm_u : T_tar * (ch.α u * (Nat.choose K t : ℝ)) =
        ch.α u * T_tar * (Nat.choose K t : ℝ) := by ring
    linarith
  · change βm ≤ if (waterfillActiveSet K t ch Qm).Nonempty then
        propFairWaterfillMultiplier K t ch T_tar Qm else βm
    rw [ite_eq_right hact]

private theorem propFairWaterfillBetaSeq_mono {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    Monotone (propFairWaterfillBetaSeq K t ch T_tar ht hT) := by
  intro m₁ m₂ hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega))
      (propFairWaterfillBetaSeq_mono_step ht ch hT (m₁ + d))

private theorem propFairWaterfillProfileSeq_mono {K t : ℕ} (ch : ChannelParams K)
    (T_tar : ℝ) [NeZero K] (ht : t < K) (hT : tMAN K t ≤ T_tar) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ k : Fin K,
      (propFairWaterfillProfileSeq K t ch T_tar ht hT m₁).Q k ≤
        (propFairWaterfillProfileSeq K t ch T_tar ht hT m₂).Q k := by
  intro m₁ m₂ hm k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega))
      (propFairWaterfillStep_ge K t ch T_tar _ k)

/-- Final proportional fairness scaling multiplier after `K` iterative water-filling refinement
steps (Section V-A, Note). -/
@[nolint defsWithUnderscore]
noncomputable def propFairWaterfillIterMultiplier (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] (ht : t < K) (hT : tMAN K t ≤ T_tar) : ℝ :=
  propFairWaterfillBetaSeq K t ch T_tar ht hT K

/-- Final proportionally fair quality profile obtained by `K` iterative water-filling refinement
steps starting from `propFairProfile` (Section V-A, Note). -/
@[nolint defsWithUnderscore]
noncomputable def propFairWaterfillIter (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K]
    (ht : t < K) (hT : tMAN K t ≤ T_tar) : QualityProfile K :=
  propFairWaterfillProfileSeq K t ch T_tar ht hT K

theorem propFairWaterfillIter_ge_one {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    1 ≤ propFairWaterfillIterMultiplier K t ch T_tar ht hT :=
  (propFairWaterfillSeq_invariants ht ch hT K).1

theorem propFairWaterfillIter_eq_scaledFairQuality {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    propFairWaterfillIter K t ch T_tar ht hT =
      scaledFairQuality ch (propFairWaterfillIterMultiplier K t ch T_tar ht hT)
        (le_trans zero_le_one (propFairWaterfillIter_ge_one ht ch hT)) := by
  ext k
  rw [scaledFairQuality_Q]
  exact (propFairWaterfillSeq_invariants ht ch hT K).2.1 k

/-- **Section V-A (Note) Iterated Monotonicity**: Iterated water-filling never decreases any
user's quality relative to the single-pass `propFairProfile`. -/
theorem propFairWaterfillIter_ge_propFair {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] (k : Fin K) :
    (propFairProfile K t ch T_tar ht hT).Q k ≤
      (propFairWaterfillIter K t ch T_tar ht hT).Q k :=
  propFairWaterfillProfileSeq_mono ch T_tar ht hT (Nat.zero_le K) k

/-- **Section V-A (Note) Iterated Feasibility**: `propFairWaterfillIter` satisfies the target
delivery time constraint `deliveryTime ≤ T_tar`. -/
theorem propFairWaterfillIter_feasible {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    deliveryTime K t ch (propFairWaterfillIter K t ch T_tar ht hT) ≤ T_tar :=
  (propFairWaterfillSeq_invariants ht ch hT K).2.2

private theorem propFairWaterfillIter_step_le_of_unsat {K t : ℕ} (ht : t < K)
    (ch : ChannelParams K) {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K]
    (hunsat_K : ∃ k : Fin K, (propFairWaterfillIter K t ch T_tar ht hT).Q k < 1) :
    ∃ m < K, ∀ {β : ℝ} (hβ : 0 ≤ β),
      deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ T_tar →
        β ≤ propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1) := by
  let satSet : ℕ → Finset (Fin K) := fun m =>
    Finset.univ.filter fun k : Fin K =>
      (propFairWaterfillProfileSeq K t ch T_tar ht hT m).Q k = 1
  have hsub : ∀ m, satSet m ⊆ satSet (m + 1) := by
    intro m k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, le_antisymm
      ((propFairWaterfillProfileSeq K t ch T_tar ht hT (m + 1)).Q_le_one k) ?_⟩
    rw [← hk.2]
    exact propFairWaterfillStep_ge K t ch T_tar _ k
  have hcard_lt : (satSet K).card < K := by
    obtain ⟨k₀, hk₀⟩ := hunsat_K
    have hssub : satSet K ⊂ (Finset.univ : Finset (Fin K)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hmem : k₀ ∈ satSet K := by rw [heq]; exact Finset.mem_univ k₀
        rw [Finset.mem_filter] at hmem
        exact ne_of_lt hk₀ hmem.2⟩
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
  have hex_eq : ∃ m < K, (satSet m).card = (satSet (m + 1)).card := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ n ≤ K, n ≤ (satSet n).card := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt : (satSet n).card < (satSet (n + 1)).card :=
          lt_of_le_of_ne (Finset.card_le_card (hsub n)) (hnone n (by omega))
        have ihn := ih (by omega)
        omega
    exact absurd (hgrow K le_rfl) (not_le_of_gt hcard_lt)
  obtain ⟨m, hmK, hm_card⟩ := hex_eq
  refine ⟨m, hmK, ?_⟩
  have hset_eq : satSet m = satSet (m + 1) :=
    Finset.eq_of_subset_of_card_le (hsub m) (le_of_eq hm_card.symm)
  obtain ⟨hβm1, hQm, _⟩ := propFairWaterfillSeq_invariants ht ch hT m
  obtain ⟨hβm2, hQm2, _⟩ := propFairWaterfillSeq_invariants ht ch hT (m + 1)
  set Qm := propFairWaterfillProfileSeq K t ch T_tar ht hT m
  set βm := propFairWaterfillBetaSeq K t ch T_tar ht hT m
  set βm1 := propFairWaterfillBetaSeq K t ch T_tar ht hT (m + 1)
  have hact : (waterfillActiveSet K t ch Qm).Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hunsat_K
    have hk₀_lt : Qm.Q k₀ < 1 :=
      lt_of_le_of_lt (propFairWaterfillProfileSeq_mono ch T_tar ht hT (Nat.le_of_lt hmK) k₀) hk₀
    by_contra hemp
    exact ne_of_lt hk₀_lt ((waterfillActiveSet_empty_iff ht ch Qm).mp hemp k₀)
  have hβm1_eq : βm1 = propFairWaterfillMultiplier K t ch T_tar Qm := dite_eq_left hact
  have hβm1_pos : 0 < βm1 := lt_of_lt_of_le zero_lt_one hβm2
  have hinf_eq :
      (waterfillActiveSet K t ch Qm).inf' hact (waterfillCandidate K t ch T_tar Qm) = βm1 := by
    rw [hβm1_eq, propFairWaterfillMultiplier, dite_eq_left hact] at hβm1_pos ⊢
    rcases le_total 0 ((waterfillActiveSet K t ch Qm).inf' hact
        (waterfillCandidate K t ch T_tar Qm)) with hpos | hneg
    · exact (max_eq_right hpos).symm
    · rw [max_eq_left hneg] at hβm1_pos
      exact absurd hβm1_pos (lt_irrefl 0)
  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf' hact
    (waterfillCandidate K t ch T_tar Qm)
  have hcand_eq : waterfillCandidate K t ch T_tar Qm w = βm1 := by
    rw [← hw_eq, hinf_eq]
  have hw_pos : 0 < waterfillUnsatLoad K t ch Qm w := (Finset.mem_filter.mp hw_mem).2
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have htight : waterfillSatLoad K t Qm w + βm1 * waterfillUnsatLoad K t ch Qm w =
      ch.α w * T_tar * (Nat.choose K t : ℝ) := by
    rw [waterfillCandidate, div_eq_iff (ne_of_gt hw_pos)] at hcand_eq
    linarith
  have hunsat_same : ∀ j : Fin K, Qm.Q j < 1 → βm1 * ch.α j < 1 := by
    intro j hj
    have hj_not_sat : j ∉ satSet m := by
      rw [Finset.mem_filter]
      intro hmem
      linarith [hmem.2]
    rw [hset_eq, Finset.mem_filter] at hj_not_sat
    have hj_lt2 : (propFairWaterfillProfileSeq K t ch T_tar ht hT (m + 1)).Q j < 1 :=
      lt_of_le_of_ne ((propFairWaterfillProfileSeq K t ch T_tar ht hT (m + 1)).Q_le_one j)
        (fun h => hj_not_sat ⟨Finset.mem_univ j, h⟩)
    rw [hQm2 j] at hj_lt2
    exact (min_lt_iff.mp hj_lt2).resolve_right (lt_irrefl 1)
  intro β hβ hfeas
  by_contra hgt
  push Not at hgt
  have hterm_ge : ∀ j ∈ Finset.range (w.1 + 1),
      (if hj : j < K then
        if Qm.Q ⟨j, hj⟩ = 1 then (Nat.choose (K - (w.1 + 1) + j) t : ℝ) else 0
      else 0) +
      βm1 * (if hj : j < K then
        if Qm.Q ⟨j, hj⟩ < 1 then ch.α ⟨j, hj⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) else 0
      else 0) ≤
      qualityAt (scaledFairQuality ch β hβ) j * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjK : j < K := by omega
    rw [dite_eq_left hjK, qualityAt_of_lt _ hjK, scaledFairQuality_Q]
    split_ifs with h1 h2 h2
    · exfalso; linarith
    · have hmin1 : 1 ≤ βm * ch.α ⟨j, hjK⟩ := by
        have hq := hQm ⟨j, hjK⟩
        rw [h1] at hq
        exact (le_min_iff.mp (by rw [← hq])).1
      have hβ_ge1 : 1 ≤ β * ch.α ⟨j, hjK⟩ := by
        have hβm_le : βm ≤ βm1 := propFairWaterfillBetaSeq_mono_step ht ch hT m
        nlinarith [ch.α_pos ⟨j, hjK⟩]
      rw [min_eq_right hβ_ge1, one_mul, mul_zero, add_zero]
    · rw [zero_add]
      have hlt1 : βm1 * ch.α ⟨j, hjK⟩ < 1 := hunsat_same ⟨j, hjK⟩ h2
      have hle_min : βm1 * ch.α ⟨j, hjK⟩ ≤ min (β * ch.α ⟨j, hjK⟩) 1 :=
        le_min (mul_le_mul_of_nonneg_right (le_of_lt hgt) (le_of_lt (ch.α_pos _))) (le_of_lt hlt1)
      have hmul := mul_le_mul_of_nonneg_right hle_min
        (Nat.cast_nonneg (Nat.choose (K - (w.1 + 1) + j) t))
      linarith
    · exact absurd (lt_of_le_of_ne (Qm.Q_le_one _) h1) h2
  have hex_strict : ∃ j₀ ∈ Finset.range (w.1 + 1),
      (if hj : j₀ < K then
        if Qm.Q ⟨j₀, hj⟩ = 1 then (Nat.choose (K - (w.1 + 1) + j₀) t : ℝ) else 0
      else 0) +
      βm1 * (if hj : j₀ < K then
        if Qm.Q ⟨j₀, hj⟩ < 1 then ch.α ⟨j₀, hj⟩ * (Nat.choose (K - (w.1 + 1) + j₀) t : ℝ) else 0
      else 0) <
      qualityAt (scaledFairQuality ch β hβ) j₀ * (Nat.choose (K - (w.1 + 1) + j₀) t : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hzero_u : waterfillUnsatLoad K t ch Qm w = 0 := by
      rw [waterfillUnsatLoad]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjK : j < K := by omega
      rw [dite_eq_left hjK]
      split_ifs with hlt
      · by_contra hne_zero
        have hpos_term : 0 < ch.α ⟨j, hjK⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) :=
          lt_of_le_of_ne (mul_nonneg (le_of_lt (ch.α_pos _)) (Nat.cast_nonneg _)) (Ne.symm hne_zero)
        have hch_pos : (0 : ℝ) < (Nat.choose (K - (w.1 + 1) + j) t : ℝ) := by
          by_contra hle0
          have h0 : (Nat.choose (K - (w.1 + 1) + j) t : ℝ) = 0 :=
            le_antisymm (le_of_not_gt hle0) (Nat.cast_nonneg _)
          rw [h0, mul_zero] at hpos_term
          exact lt_irrefl 0 hpos_term
        have hlt1 : βm1 * ch.α ⟨j, hjK⟩ < 1 := hunsat_same ⟨j, hjK⟩ hlt
        have hlt_min : βm1 * ch.α ⟨j, hjK⟩ < min (β * ch.α ⟨j, hjK⟩) 1 :=
          lt_min (mul_lt_mul_of_pos_right hgt (ch.α_pos _)) hlt1
        have hstrict := mul_lt_mul_of_pos_right hlt_min hch_pos
        have hne1 : Qm.Q ⟨j, hjK⟩ ≠ 1 := ne_of_lt hlt
        have hj_not := hnone j (Finset.mem_range.mpr hj)
        simp only [dite_eq_left hjK, ite_eq_right hne1, ite_eq_left hlt, zero_add,
          qualityAt_of_lt _ hjK, scaledFairQuality_Q] at hj_not
        linarith
      · rfl
    linarith
  have hsum_lt :
      waterfillSatLoad K t Qm w + βm1 * waterfillUnsatLoad K t ch Qm w <
        cumulLoad K t (scaledFairQuality ch β hβ) w := by
    rw [waterfillSatLoad, waterfillUnsatLoad, Finset.mul_sum, ← Finset.sum_add_distrib,
      cumulLoad_def]
    exact Finset.sum_lt_sum hterm_ge hex_strict
  have hw_feas := (deliveryTime_le_iff.mp hfeas) w
  rw [div_le_iff₀ (mul_pos (ch.α_pos w) hCt_pos)] at hw_feas
  linarith

/-- **Section V-A (Note) Unconditional Multiplier Optimality**: Whenever the iterated
water-filling profile is not completely saturated (`∃ k, Q_wf.Q k < 1`),
`propFairWaterfillIterMultiplier` is the global maximum over ALL feasible proportional scaling
factors `β ≥ 0` (removing the `hunsat` hypothesis from `propFairMultiplier_optimal`). -/
theorem propFairWaterfillIter_optimal_multiplier {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K]
    (hunsat : ∃ k : Fin K, (propFairWaterfillIter K t ch T_tar ht hT).Q k < 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (hfeas : deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ T_tar) :
    β ≤ propFairWaterfillIterMultiplier K t ch T_tar ht hT := by
  obtain ⟨m, hmK, hm_opt⟩ := propFairWaterfillIter_step_le_of_unsat ht ch hT hunsat
  exact le_trans (hm_opt hβ hfeas)
    (propFairWaterfillBetaSeq_mono ht ch hT (by omega : m + 1 ≤ K))

/-- **Section V-A (Note) Unconditional Quality Optimality**: For EVERY feasible proportional scaling
factor `β ≥ 0` (`deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ T_tar`)—with or without
saturation—every user's quality under `scaledFairQuality ch β hβ` is at most its quality under
`propFairWaterfillIter`. -/
theorem propFairWaterfillIter_optimal_quality {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K]
    {β : ℝ} (hβ : 0 ≤ β)
    (hfeas : deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ T_tar) (k : Fin K) :
    (scaledFairQuality ch β hβ).Q k ≤
      (propFairWaterfillIter K t ch T_tar ht hT).Q k := by
  by_cases hsat : ∀ j : Fin K, (propFairWaterfillIter K t ch T_tar ht hT).Q j = 1
  · rw [hsat k]
    exact (scaledFairQuality ch β hβ).Q_le_one k
  · push Not at hsat
    have hunsat : ∃ j : Fin K, (propFairWaterfillIter K t ch T_tar ht hT).Q j < 1 := by
      obtain ⟨j, hj⟩ := hsat
      exact ⟨j, lt_of_le_of_ne ((propFairWaterfillIter K t ch T_tar ht hT).Q_le_one j) hj⟩
    have hβ_le := propFairWaterfillIter_optimal_multiplier ht ch hT hunsat hβ hfeas
    rw [propFairWaterfillIter_eq_scaledFairQuality, scaledFairQuality_Q, scaledFairQuality_Q]
    exact min_le_min (mul_le_mul_of_nonneg_right hβ_le (le_of_lt (ch.α_pos k))) le_rfl

/-! ## Section V-B: Max-Min Optimization for General `T_tar` (Equations (20)–(21)) -/

/-- Max-min quality guarantee `Q_MaxMin` for general target delay `T_tar`, capped at `1`
(Section V-B, Equation (20)). -/
@[nolint defsWithUnderscore]
noncomputable def maxMinGeneralScalar (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] : ℝ :=
  min (Finset.inf' Finset.univ Finset.univ_nonempty fun w : Fin K =>
    (ch.α w * T_tar * (Nat.choose K t : ℝ)) /
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ))) 1

theorem maxMinGeneralScalar_def (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K] :
    maxMinGeneralScalar K t ch T_tar =
      min (Finset.inf' Finset.univ Finset.univ_nonempty fun w : Fin K =>
        (ch.α w * T_tar * (Nat.choose K t : ℝ)) /
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ))) 1 := by
  unfold maxMinGeneralScalar
  rfl

theorem maxMinGeneralScalar_le_one (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K] :
    maxMinGeneralScalar K t ch T_tar ≤ 1 := by
  rw [maxMinGeneralScalar_def]
  exact min_le_right _ _

/-- Max-min quality profile `Q_k = max {Q_MaxMin, α_k}` for general `T_tar ≥ T_MAN`
(Section V-B, Equation (21)). -/
@[nolint defsWithUnderscore]
noncomputable def maxMinGeneralProfile (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K]
    (_ht : t < K) (_hT : tMAN K t ≤ T_tar) : QualityProfile K where
  Q k := max (maxMinGeneralScalar K t ch T_tar) (ch.α k)
  Q_nonneg k := le_max_of_le_right (le_of_lt (ch.α_pos k))
  Q_le_one k := max_le (maxMinGeneralScalar_le_one K t ch T_tar) (ch.α_le_one k)
  Q_mono _ _ hk := max_le_max le_rfl (ch.α_mono hk)

@[simp]
theorem maxMinGeneralProfile_Q (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) [NeZero K]
    (ht : t < K) (hT : tMAN K t ≤ T_tar) (k : Fin K) :
    (maxMinGeneralProfile K t ch T_tar ht hT).Q k =
      max (maxMinGeneralScalar K t ch T_tar) (ch.α k) := by
  unfold maxMinGeneralProfile
  rfl

/-- **Section V-B Feasibility**: `maxMinGeneralProfile` achieves delivery time at most `T_tar`. -/
theorem maxMinGeneralProfile_feasible {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    deliveryTime K t ch (maxMinGeneralProfile K t ch T_tar ht hT) ≤ T_tar := by
  rw [deliveryTime_le_iff]
  intro n
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hαn_pos : 0 < ch.α n := ch.α_pos n
  have hden_n := choose_sub_choose_cast_pos (by omega : 1 ≤ n.1 + 1) (by omega) ht
  rw [div_le_iff₀ (mul_pos hαn_pos hCt_pos)]
  by_cases hcase : maxMinGeneralScalar K t ch T_tar ≤ ch.α n
  · have hload : cumulLoad K t (maxMinGeneralProfile K t ch T_tar ht hT) n ≤
        ch.α n * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
      refine cumulLoad_le_of_bound _ n fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega), maxMinGeneralProfile_Q]
      exact max_le hcase (ch.α_mono (Fin.mk_le_mk.mpr (by omega)))
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
    have hmul : ch.α n * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) ≤
        ch.α n * (Nat.choose K (t + 1) : ℝ) := by nlinarith
    have hrew : ch.α n * (Nat.choose K (t + 1) : ℝ) =
        tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
      rw [← tMAN_mul_choose ht]
      ring
    have hbound : tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) ≤
        T_tar * (ch.α n * (Nat.choose K t : ℝ)) :=
      mul_le_mul_of_nonneg_right hT (mul_nonneg (le_of_lt hαn_pos) (le_of_lt hCt_pos))
    linarith
  · push Not at hcase
    have hload : cumulLoad K t (maxMinGeneralProfile K t ch T_tar ht hT) n ≤
        maxMinGeneralScalar K t ch T_tar *
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
      refine cumulLoad_le_of_bound _ n fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega), maxMinGeneralProfile_Q]
      exact max_le le_rfl (le_trans (ch.α_mono (Fin.mk_le_mk.mpr (by omega))) (le_of_lt hcase))
    have hle_raw : maxMinGeneralScalar K t ch T_tar ≤
        (ch.α n * T_tar * (Nat.choose K t : ℝ)) /
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
      rw [maxMinGeneralScalar_def]
      exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ n))
    have hmul := (le_div_iff₀ hden_n).mp hle_raw
    have hcomm : T_tar * (ch.α n * (Nat.choose K t : ℝ)) =
        ch.α n * T_tar * (Nat.choose K t : ℝ) := by ring
    linarith

/-- **Section V-B Optimality**: For every feasible quality allocation `Q` achieving delivery time
at most `T_tar`, the worst-user quality `Q_1` cannot exceed `maxMinGeneralScalar K t ch T_tar`. -/
theorem maxMinGeneralProfile_optimal {K t : ℕ} (ht : t < K) (ch : ChannelParams K) (T_tar : ℝ)
    [NeZero K] (Q : QualityProfile K) (hQ : deliveryTime K t ch Q ≤ T_tar) :
    Q.Q ⟨0, NeZero.pos K⟩ ≤ maxMinGeneralScalar K t ch T_tar := by
  rw [maxMinGeneralScalar_def]
  refine le_min ?_ (Q.Q_le_one _)
  rw [Finset.le_inf'_iff]
  intro w _
  have hden := choose_sub_choose_cast_pos (by omega : 1 ≤ w.1 + 1) (by omega) ht
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [le_div_iff₀ hden]
  have hload_ge : Q.Q ⟨0, NeZero.pos K⟩ *
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)) ≤
      cumulLoad K t Q w := by
    rw [cumulLoad_def, ← sum_choose_shifted_cast (by omega) t, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt Q (by omega)]
    exact mul_le_mul_of_nonneg_right (Q.Q_mono (Fin.mk_le_mk.mpr (Nat.zero_le j)))
      (Nat.cast_nonneg _)
  have hw := (deliveryTime_le_iff.mp hQ) w
  rw [div_le_iff₀ (mul_pos (ch.α_pos w) hCt_pos)] at hw
  have hcomm : T_tar * (ch.α w * (Nat.choose K t : ℝ)) =
      ch.α w * T_tar * (Nat.choose K t : ℝ) := by ring
  linarith

/-! ## Section V-C: Sum-Quality Maximization (Equations (22)–(27)) -/

/-- Helper reading `ch.α j` at natural index `j` (totalized to `0` for `j ≥ K`). -/
@[nolint defsWithUnderscore]
def alphaAt {K : ℕ} (ch : ChannelParams K) (j : ℕ) : ℝ :=
  if hj : j < K then ch.α ⟨j, hj⟩ else 0

@[simp]
theorem alphaAt_of_lt {K : ℕ} (ch : ChannelParams K) {j : ℕ} (hj : j < K) :
    alphaAt ch j = ch.α ⟨j, hj⟩ := by
  unfold alphaAt
  exact dite_eq_left hj

/-- Candidate upper bound for user `n` induced by prefix constraint `w ≥ n` given previous
qualities `prev 0, ..., prev (n - 1)` (Section V-C, Equations (25)–(27)). -/
@[nolint defsWithUnderscore]
noncomputable def sumQualityCand (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (prev : ℕ → ℝ) (n w : ℕ) : ℝ :=
  (alphaAt ch w * T_tar * (Nat.choose K t : ℝ) -
    ∑ j ∈ Finset.range n, prev j * (Nat.choose (K - (w + 1) + j) t : ℝ)) /
  (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ))

theorem sumQualityCand_def (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (prev : ℕ → ℝ) (n w : ℕ) :
    sumQualityCand K t ch T_tar prev n w =
      (alphaAt ch w * T_tar * (Nat.choose K t : ℝ) -
        ∑ j ∈ Finset.range n, prev j * (Nat.choose (K - (w + 1) + j) t : ℝ)) /
      (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) := by
  unfold sumQualityCand
  rfl

/-- Recursive greedy quality sequence `Q_0, Q_1, ..., Q_{K-1}` from Equations (25)–(27),
capped at `1`. -/
@[nolint defsWithUnderscore]
noncomputable def sumQualitySeq (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ) : ℕ → ℝ
  | n =>
    if hn : n < K then
      min ((Finset.Ico n K).inf' ⟨n, Finset.left_mem_Ico.mpr hn⟩ fun w =>
        (alphaAt ch w * T_tar * (Nat.choose K t : ℝ) -
          ∑ j ∈ (Finset.range n).attach,
            sumQualitySeq K t ch T_tar j.1 * (Nat.choose (K - (w + 1) + j.1) t : ℝ)) /
        (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ))) 1
    else 0
termination_by n => n
decreasing_by
  have hj := Finset.mem_range.mp j.2
  omega

private theorem sumQualitySeq_of_lt (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    {n : ℕ} (hn : n < K) :
    sumQualitySeq K t ch T_tar n =
      min ((Finset.Ico n K).inf' ⟨n, Finset.left_mem_Ico.mpr hn⟩
        (fun w => sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) n w)) 1 := by
  rw [sumQualitySeq, dite_eq_left hn]
  congr 2
  ext w
  rw [sumQualityCand_def]
  congr 2
  exact Finset.sum_attach (Finset.range n) fun j =>
    sumQualitySeq K t ch T_tar j * (Nat.choose (K - (w + 1) + j) t : ℝ)

/-- Denominator positivity `0 < ∑_{j ∈ [n, w]} choose (K - (w + 1) + j) t` for `n ≤ w < K`
and `t < K`. -/
private theorem sumQualityDen_pos {K t n w : ℕ} (ht : t < K) (hnw : n ≤ w) (hwK : w < K) :
    (0 : ℝ) < ∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ) := by
  refine Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _) ?_
  refine ⟨w, Finset.mem_Ico.mpr ⟨hnw, by omega⟩, ?_⟩
  have hidx : K - (w + 1) + w = K - 1 := by omega
  rw [hidx]
  exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

/-- Joint inductive properties of `sumQualitySeq`: baseline domination `α_n ≤ Q_n`,
normalization `Q_n ≤ 1`, and monotonicity `Q_m ≤ Q_{m+1}`. -/
private theorem sumQualitySeq_props {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) :
    ∀ n : ℕ, ∀ hn : n < K,
      ch.α ⟨n, hn⟩ ≤ sumQualitySeq K t ch T_tar n ∧
        sumQualitySeq K t ch T_tar n ≤ 1 ∧
        ∀ m : ℕ, m < n → sumQualitySeq K t ch T_tar m ≤ sumQualitySeq K t ch T_tar n := by
  have hstep : ∀ n : ℕ, ∀ hn : n < K,
      ch.α ⟨n, hn⟩ ≤ sumQualitySeq K t ch T_tar n ∧
        sumQualitySeq K t ch T_tar n ≤ 1 ∧
        ∀ m : ℕ, m < n → sumQualitySeq K t ch T_tar m ≤ sumQualitySeq K t ch T_tar n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hge_alpha : ch.α ⟨n, hn⟩ ≤ sumQualitySeq K t ch T_tar n := by
        rw [sumQualitySeq_of_lt K t ch T_tar hn]
        refine le_min ?_ (ch.α_le_one ⟨n, hn⟩)
        refine (Finset.le_inf'_iff _ _).mpr fun w hw => ?_
        rw [Finset.mem_Ico] at hw
        have hden := sumQualityDen_pos ht hw.1 hw.2
        rw [sumQualityCand_def, le_div_iff₀ hden]
        have halpha_bound : ch.α ⟨n, hn⟩ *
            (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) ≤
            alphaAt ch w * T_tar * (Nat.choose K t : ℝ) -
              ∑ j ∈ Finset.range n,
                sumQualitySeq K t ch T_tar j * (Nat.choose (K - (w + 1) + j) t : ℝ) := by
          cases n with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.Ico_zero_eq_range,
              alphaAt_of_lt ch hw.2]
            rw [sum_choose_shifted_cast (by omega) t]
            have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (w + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
            have h1 : ch.α ⟨0, hn⟩ *
                ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w + 1)) (t + 1) : ℝ)) ≤
                ch.α ⟨w, hw.2⟩ * (Nat.choose K (t + 1) : ℝ) := by
              have hα0w : ch.α ⟨0, hn⟩ ≤ ch.α ⟨w, hw.2⟩ :=
                ch.α_mono (Fin.mk_le_mk.mpr hw.1)
              nlinarith [ch.α_pos ⟨0, hn⟩]
            have h2 : ch.α ⟨w, hw.2⟩ * (Nat.choose K (t + 1) : ℝ) =
                tMAN K t * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) := by
              rw [← tMAN_mul_choose ht]
              ring
            have hbound : tMAN K t * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) ≤
                T_tar * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) :=
              mul_le_mul_of_nonneg_right hT
                (mul_nonneg (le_of_lt (ch.α_pos ⟨w, hw.2⟩)) (le_of_lt hCt_pos))
            have hcomm : T_tar * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) =
                ch.α ⟨w, hw.2⟩ * T_tar * (Nat.choose K t : ℝ) := by ring
            linarith
          | succ m =>
            by_cases hcmp : ch.α ⟨m + 1, hn⟩ ≤ sumQualitySeq K t ch T_tar m
            · have hqm_le : sumQualitySeq K t ch T_tar m ≤
                  sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) m w := by
                have hqm := sumQualitySeq_of_lt K t ch T_tar (by omega : m < K)
                have hinf : (Finset.Ico m K).inf' ⟨m, Finset.left_mem_Ico.mpr (by omega)⟩
                    (fun u => sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) m u) ≤
                    sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) m w :=
                  Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨by omega, hw.2⟩)
                rw [hqm]
                exact le_trans (min_le_left _ _) hinf
              have hden_m := sumQualityDen_pos ht (by omega : m ≤ w) hw.2
              rw [sumQualityCand_def, le_div_iff₀ hden_m] at hqm_le
              have hsplit_ico : ∑ j ∈ Finset.Ico m (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ) =
                  (Nat.choose (K - (w + 1) + m) t : ℝ) +
                    ∑ j ∈ Finset.Ico (m + 1) (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ) := by
                rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < w + 1)]
              rw [hsplit_ico] at hqm_le
              rw [Finset.sum_range_succ]
              have hnonneg_sum : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) (w + 1),
                  (Nat.choose (K - (w + 1) + j) t : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              nlinarith
            · push Not at hcmp
              have hih_m := ih m (by omega) (by omega)
              have hα_mw : ch.α ⟨m + 1, hn⟩ ≤ ch.α ⟨w, hw.2⟩ :=
                ch.α_mono (Fin.mk_le_mk.mpr hw.1)
              have hpref : ∑ j ∈ Finset.range (m + 1),
                  sumQualitySeq K t ch T_tar j * (Nat.choose (K - (w + 1) + j) t : ℝ) ≤
                  ∑ j ∈ Finset.range (m + 1),
                    ch.α ⟨w, hw.2⟩ * (Nat.choose (K - (w + 1) + j) t : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_range] at hj
                have hqj_le : sumQualitySeq K t ch T_tar j ≤ ch.α ⟨w, hw.2⟩ := by
                  by_cases hjm : j = m
                  · subst hjm
                    exact le_trans (le_of_lt hcmp) hα_mw
                  · exact le_trans (hih_m.2.2 j (by omega)) (le_trans (le_of_lt hcmp) hα_mw)
                exact mul_le_mul_of_nonneg_right hqj_le (Nat.cast_nonneg _)
              have hsuff : ch.α ⟨m + 1, hn⟩ *
                  (∑ j ∈ Finset.Ico (m + 1) (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) ≤
                  ∑ j ∈ Finset.Ico (m + 1) (w + 1),
                    ch.α ⟨w, hw.2⟩ * (Nat.choose (K - (w + 1) + j) t : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun _ _ => ?_
                exact mul_le_mul_of_nonneg_right hα_mw (Nat.cast_nonneg _)
              have htot_eq : ∑ j ∈ Finset.range (m + 1),
                    ch.α ⟨w, hw.2⟩ * (Nat.choose (K - (w + 1) + j) t : ℝ) +
                  ∑ j ∈ Finset.Ico (m + 1) (w + 1),
                    ch.α ⟨w, hw.2⟩ * (Nat.choose (K - (w + 1) + j) t : ℝ) =
                ch.α ⟨w, hw.2⟩ *
                  ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w + 1)) (t + 1) : ℝ)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
                  Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ w + 1),
                  sum_choose_shifted_cast (by omega) t]
              rw [alphaAt_of_lt ch hw.2]
              have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (w + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
              have hrew : ch.α ⟨w, hw.2⟩ * (Nat.choose K (t + 1) : ℝ) =
                  tMAN K t * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) := by
                rw [← tMAN_mul_choose ht]
                ring
              have hbound : tMAN K t * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) ≤
                  T_tar * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) :=
                mul_le_mul_of_nonneg_right hT
                  (mul_nonneg (le_of_lt (ch.α_pos ⟨w, hw.2⟩)) (le_of_lt hCt_pos))
              have hcomm : T_tar * (ch.α ⟨w, hw.2⟩ * (Nat.choose K t : ℝ)) =
                  ch.α ⟨w, hw.2⟩ * T_tar * (Nat.choose K t : ℝ) := by ring
              have hmul_sub : ch.α ⟨w, hw.2⟩ *
                  ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w + 1)) (t + 1) : ℝ)) ≤
                  ch.α ⟨w, hw.2⟩ * (Nat.choose K (t + 1) : ℝ) := by
                nlinarith [ch.α_pos ⟨w, hw.2⟩]
              linarith
        exact halpha_bound
      have hle_one : sumQualitySeq K t ch T_tar n ≤ 1 := by
        rw [sumQualitySeq_of_lt K t ch T_tar hn]
        exact min_le_right _ _
      have hsucc : ∀ k : ℕ, k + 1 ≤ n →
          sumQualitySeq K t ch T_tar k ≤ sumQualitySeq K t ch T_tar (k + 1) := by
        intro k hk1
        by_cases hkn : k + 1 = n
        · subst hkn
          rw [sumQualitySeq_of_lt K t ch T_tar hn]
          refine le_min ?_ (ih k (by omega) (by omega)).2.1
          refine (Finset.le_inf'_iff _ _).mpr fun w hw => ?_
          rw [Finset.mem_Ico] at hw
          have hden := sumQualityDen_pos ht hw.1 hw.2
          rw [sumQualityCand_def, le_div_iff₀ hden]
          have hqk_le : sumQualitySeq K t ch T_tar k ≤
              sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) k w := by
            rw [sumQualitySeq_of_lt K t ch T_tar (by omega : k < K)]
            exact le_trans (min_le_left _ _)
              (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨by omega, hw.2⟩))
          have hden_k := sumQualityDen_pos ht (by omega : k ≤ w) hw.2
          rw [sumQualityCand_def, le_div_iff₀ hden_k] at hqk_le
          have hsplit : ∑ j ∈ Finset.Ico k (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ) =
              (Nat.choose (K - (w + 1) + k) t : ℝ) +
                ∑ j ∈ Finset.Ico (k + 1) (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ) := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < w + 1)]
          rw [hsplit] at hqk_le
          rw [Finset.sum_range_succ]
          linarith
        · exact (ih (k + 1) (by omega) (by omega)).2.2 k (by omega)
      have hmono : ∀ m : ℕ, m < n →
          sumQualitySeq K t ch T_tar m ≤ sumQualitySeq K t ch T_tar n := by
        intro m hm
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hm
        clear ih hn hge_alpha hle_one hm
        induction d generalizing n with
        | zero =>
          subst hd
          exact hsucc m le_rfl
        | succ d ihd =>
          have hmid : sumQualitySeq K t ch T_tar m ≤ sumQualitySeq K t ch T_tar (m + d + 1) :=
            ihd (m + d + 1) (fun k hk1 => hsucc k (by omega)) rfl
          have hlast : sumQualitySeq K t ch T_tar (m + d + 1) ≤ sumQualitySeq K t ch T_tar n := by
            have h1 := hsucc (m + d + 1) (by omega)
            have hrew_idx : m + d + 1 + 1 = n := by omega
            rw [hrew_idx] at h1
            exact h1
          exact le_trans hmid hlast
      exact ⟨hge_alpha, hle_one, hmono⟩
  exact hstep

/-- Sum-quality maximizing allocation `Q` computed sequentially by Equations (25)–(27) and
capped at `1` (Section V-C). -/
@[nolint defsWithUnderscore]
noncomputable def sumQualityProfile (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (ht : t < K) (hT : tMAN K t ≤ T_tar) : QualityProfile K where
  Q k := sumQualitySeq K t ch T_tar k.1
  Q_nonneg k := le_trans (le_of_lt (ch.α_pos k)) (sumQualitySeq_props ht ch hT k.1 k.2).1
  Q_le_one k := (sumQualitySeq_props ht ch hT k.1 k.2).2.1
  Q_mono k₁ k₂ hk := by
    by_cases heq : k₁.1 = k₂.1
    · dsimp only
      rw [heq]
    · exact (sumQualitySeq_props ht ch hT k₂.1 k₂.2).2.2 k₁.1 (lt_of_le_of_ne hk heq)

theorem sumQualityProfile_Q (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (ht : t < K) (hT : tMAN K t ≤ T_tar) (k : Fin K) :
    (sumQualityProfile K t ch T_tar ht hT).Q k = sumQualitySeq K t ch T_tar k.1 := by
  unfold sumQualityProfile
  rfl

private theorem qualityAt_sumQualityProfile (K t : ℕ) (ch : ChannelParams K) (T_tar : ℝ)
    (ht : t < K) (hT : tMAN K t ≤ T_tar) {j : ℕ} (hj : j < K) :
    qualityAt (sumQualityProfile K t ch T_tar ht hT) j = sumQualitySeq K t ch T_tar j := by
  rw [qualityAt_of_lt _ hj, sumQualityProfile_Q]

/-- **Section V-C Property 1 (Baseline Domination)**: Every user receives quality at least its
normalized channel strength `α_k`. -/
theorem sumQualityProfile_ge_alpha {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) (k : Fin K) :
    ch.α k ≤ (sumQualityProfile K t ch T_tar ht hT).Q k := by
  rw [sumQualityProfile_Q]
  exact (sumQualitySeq_props ht ch hT k.1 k.2).1

/-- **Section V-C Property 2 (Feasibility)**: `sumQualityProfile` satisfies the target delivery
time constraint `deliveryTime K t ch (sumQualityProfile K t ch T_tar ht hT) ≤ T_tar`. -/
theorem sumQualityProfile_feasible {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] :
    deliveryTime K t ch (sumQualityProfile K t ch T_tar ht hT) ≤ T_tar := by
  rw [deliveryTime_le_iff]
  intro w
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ (mul_pos (ch.α_pos w) hCt_pos)]
  have hqw_le : sumQualitySeq K t ch T_tar w.1 ≤
      sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) w.1 w.1 := by
    rw [sumQualitySeq_of_lt K t ch T_tar w.2]
    exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.left_mem_Ico.mpr w.2))
  have hden := sumQualityDen_pos ht le_rfl w.2
  rw [sumQualityCand_def, le_div_iff₀ hden, alphaAt_of_lt ch w.2] at hqw_le
  have hico_single : ∑ j ∈ Finset.Ico w.1 (w.1 + 1), (Nat.choose (K - (w.1 + 1) + j) t : ℝ) =
      (Nat.choose (K - (w.1 + 1) + w.1) t : ℝ) := by
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  rw [hico_single] at hqw_le
  rw [cumulLoad_def, Finset.sum_range_succ]
  have hsum_eq : ∑ j ∈ Finset.range w.1,
      qualityAt (sumQualityProfile K t ch T_tar ht hT) j *
        (Nat.choose (K - (w.1 + 1) + j) t : ℝ) =
      ∑ j ∈ Finset.range w.1,
        sumQualitySeq K t ch T_tar j * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_sumQualityProfile K t ch T_tar ht hT (by omega)]
  rw [hsum_eq, qualityAt_sumQualityProfile K t ch T_tar ht hT w.2]
  nlinarith

/-- **Section V-C Property 3 (Componentwise Max-Min Domination)**: For every user `k`, the
sum-quality maximizing allocation is at least as large as the max-min quality allocation. -/
theorem maxMin_le_sumQuality {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K] (k : Fin K) :
    (maxMinGeneralProfile K t ch T_tar ht hT).Q k ≤
      (sumQualityProfile K t ch T_tar ht hT).Q k := by
  rw [maxMinGeneralProfile_Q]
  refine max_le ?_ (sumQualityProfile_ge_alpha ht ch hT k)
  have h0 : (sumQualityProfile K t ch T_tar ht hT).Q ⟨0, NeZero.pos K⟩ =
      maxMinGeneralScalar K t ch T_tar := by
    rw [sumQualityProfile_Q, sumQualitySeq_of_lt K t ch T_tar (NeZero.pos K),
      maxMinGeneralScalar_def]
    congr 1
    refine le_antisymm ?_ ?_
    · refine (Finset.le_inf'_iff _ _).mpr fun w _ => ?_
      refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨Nat.zero_le w.1, w.2⟩)) ?_
      rw [sumQualityCand_def, Finset.range_zero, Finset.sum_empty, sub_zero,
        Nat.Ico_zero_eq_range, alphaAt_of_lt ch w.2, sum_choose_shifted_cast (by omega) t]
    · refine (Finset.le_inf'_iff _ _).mpr fun w hw => ?_
      rw [Finset.mem_Ico] at hw
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨w, hw.2⟩ : Fin K))) ?_
      rw [sumQualityCand_def, Finset.range_zero, Finset.sum_empty, sub_zero,
        Nat.Ico_zero_eq_range, alphaAt_of_lt ch hw.2, sum_choose_shifted_cast (by omega) t]
  rw [← h0]
  exact (sumQualityProfile K t ch T_tar ht hT).Q_mono (Fin.mk_le_mk.mpr (Nat.zero_le k.1))

/-- Abel summation-by-parts bound: if partial sums `S r = ∑_{i < r} d i` are non-negative for all
`r ≤ n` and weights `c` are monotone (`c r ≤ c (r + 1)`), then
`∑_{j < n} d j * c j ≤ (∑_{i < n} d i) * B` for any upper bound `B ≥ c n`. -/
private theorem abel_weighted_sum_le (d c : ℕ → ℝ)
    (hc_mono : ∀ r, c r ≤ c (r + 1)) {B : ℝ} (n : ℕ) (hB : c n ≤ B)
    (hS : ∀ r ≤ n, 0 ≤ ∑ i ∈ Finset.range r, d i) :
    ∑ j ∈ Finset.range n, d j * c j ≤ (∑ i ∈ Finset.range n, d i) * B := by
  have hstep : ∀ m : ℕ, (∀ r ≤ m, 0 ≤ ∑ i ∈ Finset.range r, d i) →
      ∑ j ∈ Finset.range m, d j * c j ≤ (∑ i ∈ Finset.range m, d i) * c m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hSk
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := ih (fun r hr => hSk r (by omega))
      have hSk1 : 0 ≤ ∑ i ∈ Finset.range k, d i + d k := by
        have := hSk (k + 1) le_rfl
        rw [Finset.sum_range_succ] at this
        exact this
      have hck := hc_mono k
      nlinarith
  exact le_trans (hstep n hS)
    (mul_le_mul_of_nonneg_left hB (hS n le_rfl))

/-- **Section V-C Property 4 (Global Sum-Quality Optimality)**: For EVERY feasible quality
allocation `Q : QualityProfile K` satisfying `deliveryTime K t ch Q ≤ T_tar`, the total served
quality `∑ k : Fin K, Q.Q k` cannot exceed that of `sumQualityProfile`. -/
theorem sumQualityProfile_optimal {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) [NeZero K]
    (Q : QualityProfile K) (hQ : deliveryTime K t ch Q ≤ T_tar) :
    ∑ k : Fin K, Q.Q k ≤ ∑ k : Fin K, (sumQualityProfile K t ch T_tar ht hT).Q k := by
  let Q_star := sumQualityProfile K t ch T_tar ht hT
  have hprefix : ∀ m : ℕ, m ≤ K →
      ∑ i ∈ Finset.range m, qualityAt Q i ≤ ∑ i ∈ Finset.range m, qualityAt Q_star i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmK
      cases m with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hih_n : ∑ i ∈ Finset.range n, qualityAt Q i ≤
            ∑ i ∈ Finset.range n, qualityAt Q_star i := ih n (by omega) (by omega)
        by_cases hsat : Q_star.Q ⟨n, hmK⟩ = 1
        · rw [qualityAt_of_lt Q hmK, qualityAt_of_lt Q_star hmK, hsat]
          have hQn_le : Q.Q ⟨n, hmK⟩ ≤ 1 := Q.Q_le_one ⟨n, hmK⟩
          linarith
        · have hlt1 : Q_star.Q ⟨n, hmK⟩ < 1 := lt_of_le_of_ne (Q_star.Q_le_one _) hsat
          have hseq_n : Q_star.Q ⟨n, hmK⟩ = sumQualitySeq K t ch T_tar n :=
            sumQualityProfile_Q K t ch T_tar ht hT ⟨n, hmK⟩
          rw [hseq_n, sumQualitySeq_of_lt K t ch T_tar hmK] at hlt1
          have hmin_lt :
              (Finset.Ico n K).inf' ⟨n, Finset.left_mem_Ico.mpr hmK⟩
                (fun w => sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) n w) < 1 := by
            by_contra hge1
            push Not at hge1
            rw [min_eq_right hge1] at hlt1
            exact lt_irrefl 1 hlt1
          obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf'
            ⟨n, Finset.left_mem_Ico.mpr hmK⟩
            (fun w => sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) n w)
          rw [Finset.mem_Ico] at hw_mem
          have hstar_eq : Q_star.Q ⟨n, hmK⟩ =
              sumQualityCand K t ch T_tar (sumQualitySeq K t ch T_tar) n w := by
            rw [hseq_n, sumQualitySeq_of_lt K t ch T_tar hmK, min_eq_left (le_of_lt hmin_lt), hw_eq]
          have hden := sumQualityDen_pos ht hw_mem.1 hw_mem.2
          rw [sumQualityCand_def, eq_div_iff (ne_of_gt hden), alphaAt_of_lt ch hw_mem.2] at hstar_eq
          have hw_feas := (deliveryTime_le_iff.mp hQ) ⟨w, hw_mem.2⟩
          have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          rw [div_le_iff₀ (mul_pos (ch.α_pos ⟨w, hw_mem.2⟩) hCt_pos)] at hw_feas
          have hQ_lower : ∑ j ∈ Finset.range n,
                qualityAt Q j * (Nat.choose (K - (w + 1) + j) t : ℝ) +
              Q.Q ⟨n, hmK⟩ *
                (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) ≤
              cumulLoad K t Q ⟨w, hw_mem.2⟩ := by
            rw [cumulLoad_def,
              ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ w + 1), Finset.mul_sum]
            refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
            rw [Finset.mem_Ico] at hj
            rw [qualityAt_of_lt Q (by omega)]
            exact mul_le_mul_of_nonneg_right (Q.Q_mono (Fin.mk_le_mk.mpr hj.1))
              (Nat.cast_nonneg _)
          have hstar_pref : ∑ j ∈ Finset.range n,
                sumQualitySeq K t ch T_tar j * (Nat.choose (K - (w + 1) + j) t : ℝ) =
              ∑ j ∈ Finset.range n,
                qualityAt Q_star j * (Nat.choose (K - (w + 1) + j) t : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [qualityAt_sumQualityProfile K t ch T_tar ht hT (by omega)]
          rw [hstar_pref] at hstar_eq
          have habel := abel_weighted_sum_le
            (fun j => qualityAt Q_star j - qualityAt Q j)
            (fun j => (Nat.choose (K - (w + 1) + j) t : ℝ))
            (fun r => Nat.cast_le.mpr (Nat.choose_le_choose t (by omega)))
            (B := ∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ))
            n
            (Finset.single_le_sum
              (f := fun i => (Nat.choose (K - (w + 1) + i) t : ℝ))
              (fun _ _ => Nat.cast_nonneg _)
              (Finset.left_mem_Ico.mpr (by omega : n < w + 1)))
            (fun r hr => by
              rw [Finset.sum_sub_distrib, sub_nonneg]
              exact ih r (by omega) (by omega))
          have hdiff_sum : ∑ j ∈ Finset.range n,
                (qualityAt Q_star j - qualityAt Q j) * (Nat.choose (K - (w + 1) + j) t : ℝ) =
              ∑ j ∈ Finset.range n,
                qualityAt Q_star j * (Nat.choose (K - (w + 1) + j) t : ℝ) -
              ∑ j ∈ Finset.range n,
                qualityAt Q j * (Nat.choose (K - (w + 1) + j) t : ℝ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hdiff_sum, Finset.sum_sub_distrib] at habel
          have hmul_le : Q.Q ⟨n, hmK⟩ *
              (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) ≤
              (Q_star.Q ⟨n, hmK⟩ +
                (∑ i ∈ Finset.range n, qualityAt Q_star i -
                  ∑ i ∈ Finset.range n, qualityAt Q i)) *
              (∑ j ∈ Finset.Ico n (w + 1), (Nat.choose (K - (w + 1) + j) t : ℝ)) := by
            nlinarith
          have hQn_bound : Q.Q ⟨n, hmK⟩ ≤ Q_star.Q ⟨n, hmK⟩ +
              (∑ i ∈ Finset.range n, qualityAt Q_star i -
                ∑ i ∈ Finset.range n, qualityAt Q i) :=
            le_of_mul_le_mul_right hmul_le hden
          rw [qualityAt_of_lt Q hmK, qualityAt_of_lt Q_star hmK]
          linarith
  have hK := hprefix K le_rfl
  have hQ_eq : ∑ k : Fin K, Q.Q k = ∑ k : Fin K, qualityAt Q k.1 :=
    Finset.sum_congr rfl fun k _ => (qualityAt_of_lt Q k.2).symm
  have hQ_star_eq : ∑ k : Fin K, Q_star.Q k = ∑ k : Fin K, qualityAt Q_star k.1 :=
    Finset.sum_congr rfl fun k _ => (qualityAt_of_lt Q_star k.2).symm
  rw [hQ_eq, hQ_star_eq, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact hK

end Papers.arxiv_2403_01558

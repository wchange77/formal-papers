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

public section

namespace Papers.arxiv_2403_01558

open Finset

/-!
# Two-Type Channels and Fundamental Quality-Delay Guarantees

This module formalizes Section III and Appendices A–B of:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1`.

Specifically, we establish:
1. **Theorem 2** (`theorem_two_type_le`, `theorem_two_type_eq`, Equation (11)): upper bound and
   exact characterization of the achievable delivery time for two-type degraded channels where the
   first `w` users have channel strength `α` and quality `Q` while the remaining `K - w` users
   have channel strength `1` and quality `1`.
2. **Corollary 1** (`corollary_max_quality_delay`, `corollary_max_quality_optimal`,
   `corollary_max_quality_gt_baseline`, Equation (12)): maximum degraded-user quality `Q⋆`
   preserving the Maddah-Ali–Niesen baseline delay `T_MAN`.
3. **Corollary 2** (`corollary_alpha_guarantee`, Equation (13), Appendix A): setting `Q_k = α_k`
   achieves delivery time at most `T_MAN`.
4. **Corollary 3** (`corollary_maxMin_delay`, `corollary_maxMin_optimal`, Equations (14)–(15),
   Appendix B): max-min quality allocation `Q_k = max {α_k, Q̂}` achieves exact delivery time
   `T_MAN` and maximizes the worst-user quality `Q_1`.
5. **Corollary 4** (`corollary_fairness_guarantee`, Equation (16)): proportional fairness scaling
   `Q_k(β) = min {β α_k, 1}` achieves any target delay `T_tar ≥ T_MAN`.
-/

/-! ## Section III: Two-Type Channel and Quality Profiles (Theorem 2, Equation (11)) -/

/-- Two-type channel strength profile where the first `w` users have channel strength `α ∈ (0, 1]`
and the remaining `K - w` users have unit channel strength `1` (Section III, Theorem 2). -/
@[nolint defsWithUnderscore]
def twoTypeChannelParams (K w : ℕ) (hw1 : 1 ≤ w) (hwK : w < K) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : ChannelParams K where
  α k := if k.1 < w then α else 1
  α_pos k := by
    split_ifs
    · exact hα0
    · exact zero_lt_one
  α_le_one k := by
    split_ifs
    · exact hα1
    · exact le_rfl
  α_mono k₁ k₂ hk := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact hα1
    · have hwK' : 1 < K := lt_of_le_of_lt hw1 hwK
      omega
    · exact le_rfl

@[simp]
theorem twoTypeChannelParams_α_apply (K w : ℕ) (hw1 : 1 ≤ w) (hwK : w < K) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (k : Fin K) :
    (twoTypeChannelParams K w hw1 hwK α hα0 hα1).α k = if k.1 < w then α else 1 := by
  unfold twoTypeChannelParams
  rfl

theorem twoTypeChannelParams_α_of_lt {K w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {k : Fin K} (hk : k.1 < w) :
    (twoTypeChannelParams K w hw1 hwK α hα0 hα1).α k = α := by
  rw [twoTypeChannelParams_α_apply]
  exact ite_eq_left_iff.mpr fun h => absurd hk h

theorem twoTypeChannelParams_α_of_ge {K w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {k : Fin K} (hk : w ≤ k.1) :
    (twoTypeChannelParams K w hw1 hwK α hα0 hα1).α k = 1 := by
  rw [twoTypeChannelParams_α_apply]
  exact ite_eq_right_iff.mpr fun h => by omega

/-- Two-type quality allocation where the first `w` users receive quality `Q ∈ [0, 1]` and the
remaining `K - w` users receive full quality `1` (Section III, Theorem 2). -/
@[nolint defsWithUnderscore]
def twoTypeQualityProfile (K w : ℕ) (hwK : w < K) (Q : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) : QualityProfile K where
  Q k := if k.1 < w then Q else 1
  Q_nonneg k := by
    split_ifs
    · exact hQ0
    · exact zero_le_one
  Q_le_one k := by
    split_ifs
    · exact hQ1
    · exact le_rfl
  Q_mono k₁ k₂ hk := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact hQ1
    · have hk₂ : k₂.1 < K := lt_trans h₂ hwK
      omega
    · exact le_rfl

@[simp]
theorem twoTypeQualityProfile_Q_apply (K w : ℕ) (hwK : w < K) (Q : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (k : Fin K) :
    (twoTypeQualityProfile K w hwK Q hQ0 hQ1).Q k = if k.1 < w then Q else 1 := by
  unfold twoTypeQualityProfile
  rfl

theorem twoTypeQualityProfile_Q_of_lt {K w : ℕ} (hwK : w < K) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {k : Fin K} (hk : k.1 < w) :
    (twoTypeQualityProfile K w hwK Q hQ0 hQ1).Q k = Q := by
  rw [twoTypeQualityProfile_Q_apply]
  exact ite_eq_left_iff.mpr fun h => absurd hk h

theorem twoTypeQualityProfile_Q_of_ge {K w : ℕ} (hwK : w < K) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {k : Fin K} (hk : w ≤ k.1) :
    (twoTypeQualityProfile K w hwK Q hQ0 hQ1).Q k = 1 := by
  rw [twoTypeQualityProfile_Q_apply]
  exact ite_eq_right_iff.mpr fun h => by omega

/-- Real-cast shifted Hockey-stick identity. -/
private theorem sum_choose_shifted_real {K m : ℕ} (hm : m ≤ K) (t : ℕ) :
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

/-- Cumulative information load for any prefix `u.1 < w` in the two-type quality profile. -/
private theorem cumulLoad_twoType_of_lt {K t w : ℕ} (hwK : w < K) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) {u : Fin K} (hu : u.1 < w) :
    cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) u =
      Q * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) := by
  rw [cumulLoad_def]
  have hsum : ∑ j ∈ Finset.range (u.1 + 1),
      qualityAt (twoTypeQualityProfile K w hwK Q hQ0 hQ1) j *
        (Nat.choose (K - (u.1 + 1) + j) t : ℝ) =
      ∑ j ∈ Finset.range (u.1 + 1), Q * (Nat.choose (K - (u.1 + 1) + j) t : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt _ (by omega),
      twoTypeQualityProfile_Q_of_lt hwK hQ0 hQ1 (by dsimp; omega)]
  rw [hsum, ← Finset.mul_sum, sum_choose_shifted_real (by omega) t]

/-- Delay term for prefix `u.1 < w` in the two-type channel. -/
private theorem twoType_term_of_lt {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K)
    {α Q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    {u : Fin K} (hu : u.1 < w) :
    cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) u /
      ((twoTypeChannelParams K w hw1 hwK α hα0 hα1).α u * (Nat.choose K t : ℝ)) =
      (Q / α) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ)) := by
  rw [cumulLoad_twoType_of_lt hwK hQ0 hQ1 hu,
    twoTypeChannelParams_α_of_lt hw1 hwK hα0 hα1 hu]
  ring

/-- Upper bound on cumulative load for any `QualityProfile K` bounded above by `B`. -/
private theorem cumulLoad_le_of_forall_le {K t : ℕ} (Q : QualityProfile K) (u : Fin K)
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
        rw [sum_choose_shifted_real (by omega) t]

/-- **Theorem 2 (Upper Bound, Equation (11))**: In a two-type degraded channel where the first
`w` users have channel strength `α` and quality `Q` while the remaining `K - w` users have
channel strength `1` and quality `1`, the achievable delivery time is bounded above by
`max { (Q / α) * (choose K (t + 1) - choose (K - w) (t + 1)) / choose K t, T_MAN }`. -/
theorem theorem_two_type_le {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α Q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    let _ : NeZero K := ⟨by omega⟩
    deliveryTime K t (twoTypeChannelParams K w hw1 hwK α hα0 hα1)
      (twoTypeQualityProfile K w hwK Q hQ0 hQ1) ≤
      twoTypeDeliveryTime K t w α Q := by
  let _ : NeZero K := ⟨by omega⟩
  rw [deliveryTime_le_iff]
  intro u
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_cases hu : u.1 < w
  · rw [twoType_term_of_lt hw1 hwK hα0 hα1 hQ0 hQ1 hu]
    refine le_trans ?_ (le_max_left _ _)
    have hmono : (Nat.choose (K - w) (t + 1) : ℝ) ≤ (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose (t + 1) (by omega))
    have hdiff : (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ) ≤
        (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ) := by linarith
    have hdiv : ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ) ≤
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
          (Nat.choose K t : ℝ) :=
      div_le_div_of_nonneg_right hdiff (le_of_lt hCt_pos)
    exact mul_le_mul_of_nonneg_left hdiv (div_nonneg hQ0 (le_of_lt hα0))
  · push Not at hu
    refine le_trans ?_ (le_max_right _ _)
    rw [twoTypeChannelParams_α_of_ge hw1 hwK hα0 hα1 hu, one_mul]
    have hload : cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) u ≤
        1 * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ)) := by
      refine cumulLoad_le_of_forall_le _ u fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega)]
      exact (twoTypeQualityProfile K w hwK Q hQ0 hQ1).Q_le_one _
    have hle_tman : cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) u ≤
        tMAN K t * (Nat.choose K t : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (u.1 + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
      linarith [tMAN_mul_choose ht]
    exact (div_le_iff₀ hCt_pos).mpr hle_tman

/-- **Theorem 2 (Exact Equality Regime, Equation (11))**: Exact equality
`deliveryTime = twoTypeDeliveryTime` holds whenever `w ≤ t`, `Q = 1`, or the degraded-group
term dominates `T_MAN`. -/
theorem theorem_two_type_eq {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α Q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hcond : w ≤ t ∨ Q = 1 ∨
      tMAN K t ≤ (Q / α) *
        (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
          (Nat.choose K t : ℝ))) :
    let _ : NeZero K := ⟨by omega⟩
    deliveryTime K t (twoTypeChannelParams K w hw1 hwK α hα0 hα1)
      (twoTypeQualityProfile K w hwK Q hQ0 hQ1) =
      twoTypeDeliveryTime K t w α Q := by
  let _ : NeZero K := ⟨by omega⟩
  refine le_antisymm (theorem_two_type_le hw1 hwK ht hα0 hα1 hQ0 hQ1) ?_
  rw [twoTypeDeliveryTime_def]
  refine max_le ?_ ?_
  · let uw : Fin K := ⟨w - 1, by omega⟩
    have huw : uw.1 < w := by dsimp [uw]; omega
    have hidx : K - (uw.1 + 1) = K - w := by dsimp [uw]; omega
    have hterm := twoType_term_of_lt (t := t) hw1 hwK hα0 hα1 hQ0 hQ1 huw
    rw [hidx] at hterm
    rw [← hterm]
    exact term_le_deliveryTime K t _ _ uw
  · have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    let uK : Fin K := ⟨K - 1, by omega⟩
    have huK : w ≤ uK.1 := by dsimp [uK]; omega
    rcases hcond with hwt | rfl | hdom
    · have hloadK : cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) uK =
          (Nat.choose K (t + 1) : ℝ) := by
        rw [cumulLoad_def]
        have hidxK : uK.1 + 1 = K := by dsimp [uK]; omega
        rw [hidxK]
        have hcongr : ∑ j ∈ Finset.range K,
            qualityAt (twoTypeQualityProfile K w hwK Q hQ0 hQ1) j *
              (Nat.choose (K - K + j) t : ℝ) =
            ∑ j ∈ Finset.range K, (Nat.choose (K - K + j) t : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          by_cases hjw : j < w
          · have hch0 : Nat.choose (K - K + j) t = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            rw [hch0]
            simp
          · rw [qualityAt_of_lt _ hj,
              twoTypeQualityProfile_Q_of_ge hwK hQ0 hQ1 (by dsimp; omega), one_mul]
        rw [hcongr, sum_choose_shifted_real le_rfl t, Nat.sub_self, Nat.choose_zero_succ]
        simp
      have htermK : cumulLoad K t (twoTypeQualityProfile K w hwK Q hQ0 hQ1) uK /
          ((twoTypeChannelParams K w hw1 hwK α hα0 hα1).α uK * (Nat.choose K t : ℝ)) =
          tMAN K t := by
        rw [twoTypeChannelParams_α_of_ge hw1 hwK hα0 hα1 huK, one_mul, hloadK,
          ← tMAN_mul_choose ht, mul_div_cancel_right₀ _ (ne_of_gt hCt_pos)]
      rw [← htermK]
      exact term_le_deliveryTime K t _ _ uK
    · have hloadK : cumulLoad K t (twoTypeQualityProfile K w hwK 1 hQ0 hQ1) uK =
          (Nat.choose K (t + 1) : ℝ) := by
        rw [cumulLoad_def]
        have hidxK : uK.1 + 1 = K := by dsimp [uK]; omega
        rw [hidxK]
        have hcongr : ∑ j ∈ Finset.range K,
            qualityAt (twoTypeQualityProfile K w hwK 1 hQ0 hQ1) j *
              (Nat.choose (K - K + j) t : ℝ) =
            ∑ j ∈ Finset.range K, (Nat.choose (K - K + j) t : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [qualityAt_of_lt _ hj, twoTypeQualityProfile_Q_apply, ite_self, one_mul]
        rw [hcongr, sum_choose_shifted_real le_rfl t, Nat.sub_self, Nat.choose_zero_succ]
        simp
      have htermK : cumulLoad K t (twoTypeQualityProfile K w hwK 1 hQ0 hQ1) uK /
          ((twoTypeChannelParams K w hw1 hwK α hα0 hα1).α uK * (Nat.choose K t : ℝ)) =
          tMAN K t := by
        rw [twoTypeChannelParams_α_of_ge hw1 hwK hα0 hα1 huK, one_mul, hloadK,
          ← tMAN_mul_choose ht, mul_div_cancel_right₀ _ (ne_of_gt hCt_pos)]
      rw [← htermK]
      exact term_le_deliveryTime K t _ _ uK
    · refine le_trans hdom ?_
      let uw : Fin K := ⟨w - 1, by omega⟩
      have huw : uw.1 < w := by dsimp [uw]; omega
      have hidx : K - (uw.1 + 1) = K - w := by dsimp [uw]; omega
      have hterm := twoType_term_of_lt (t := t) hw1 hwK hα0 hα1 hQ0 hQ1 huw
      rw [hidx] at hterm
      rw [← hterm]
      exact term_le_deliveryTime K t _ _ uw

/-! ## Section III: Maximum Degraded-User Quality at `T_MAN` (Corollary 1, Equation (12)) -/

/-- Non-negativity of `twoTypeOptQuality` (`0 ≤ Q⋆`, Equation (12)). -/
theorem twoTypeOptQuality_nonneg {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α : ℝ} (hα0 : 0 < α) :
    0 ≤ twoTypeOptQuality K t w α := by
  rw [twoTypeOptQuality_def]
  refine le_min ?_ zero_le_one
  have hden := choose_sub_choose_cast_pos hw1 (le_of_lt hwK) ht
  exact div_nonneg (mul_nonneg (le_of_lt hα0) (Nat.cast_nonneg _)) (le_of_lt hden)

/-- Upper normalization `twoTypeOptQuality K t w α ≤ 1` (Equation (12)). -/
theorem twoTypeOptQuality_le_one (K t w : ℕ) (α : ℝ) :
    twoTypeOptQuality K t w α ≤ 1 := by
  rw [twoTypeOptQuality_def]
  exact min_le_right _ _

/-- `twoTypeOptQuality` is always at least the baseline `α` for `0 < α ≤ 1`. -/
theorem twoTypeOptQuality_ge_baseline {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α ≤ twoTypeOptQuality K t w α := by
  rw [twoTypeOptQuality_def]
  refine le_min ?_ hα1
  have hden := choose_sub_choose_cast_pos hw1 (le_of_lt hwK) ht
  rw [le_div_iff₀ hden]
  have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - w) (t + 1) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Corollary 1 (Delay Achievement, Equation (12))**: Setting `Q⋆ = twoTypeOptQuality K t w α`
achieves the exact Maddah-Ali–Niesen baseline delay `T_MAN` in both `twoTypeDeliveryTime` and
`deliveryTime`. -/
theorem corollary_max_quality_delay {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let _ : NeZero K := ⟨by omega⟩
    let Q_star := twoTypeOptQuality K t w α
    twoTypeDeliveryTime K t w α Q_star = tMAN K t ∧
      deliveryTime K t (twoTypeChannelParams K w hw1 hwK α hα0 hα1)
        (twoTypeQualityProfile K w hwK Q_star
          (twoTypeOptQuality_nonneg hw1 hwK ht hα0) (twoTypeOptQuality_le_one K t w α)) =
        tMAN K t := by
  let _ : NeZero K := ⟨by omega⟩
  dsimp only
  have hden := choose_sub_choose_cast_pos hw1 (le_of_lt hwK) ht
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hQ_le_ratio : twoTypeOptQuality K t w α ≤
      (α * (Nat.choose K (t + 1) : ℝ)) /
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) := by
    rw [twoTypeOptQuality_def]
    exact min_le_left _ _
  have hterm_le : (twoTypeOptQuality K t w α / α) *
      (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ)) ≤ tMAN K t := by
    have hmul : twoTypeOptQuality K t w α *
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) ≤
        α * (Nat.choose K (t + 1) : ℝ) := (le_div_iff₀ hden).mp hQ_le_ratio
    have hpos : (0 : ℝ) < α * (Nat.choose K t : ℝ) := mul_pos hα0 hCt_pos
    have hmul2 : twoTypeOptQuality K t w α *
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) ≤
        tMAN K t * (α * (Nat.choose K t : ℝ)) := by
      have hrew : α * (Nat.choose K (t + 1) : ℝ) = tMAN K t * (α * (Nat.choose K t : ℝ)) := by
        rw [← tMAN_mul_choose ht]
        ring
      linarith
    have hdiv := (div_le_iff₀ hpos).mpr hmul2
    calc
      (twoTypeOptQuality K t w α / α) *
          (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
            (Nat.choose K t : ℝ))
        = (twoTypeOptQuality K t w α *
            ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ))) /
            (α * (Nat.choose K t : ℝ)) := by ring
      _ ≤ tMAN K t := hdiv
  have htwo : twoTypeDeliveryTime K t w α (twoTypeOptQuality K t w α) = tMAN K t := by
    rw [twoTypeDeliveryTime_def]
    exact max_eq_right hterm_le
  refine ⟨htwo, ?_⟩
  rw [← htwo]
  refine theorem_two_type_eq hw1 hwK ht hα0 hα1
    (twoTypeOptQuality_nonneg hw1 hwK ht hα0) (twoTypeOptQuality_le_one K t w α) ?_
  by_cases hsat : (α * (Nat.choose K (t + 1) : ℝ)) /
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) ≤ 1
  · right; right
    have hQeq : twoTypeOptQuality K t w α =
        (α * (Nat.choose K (t + 1) : ℝ)) /
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) := by
      rw [twoTypeOptQuality_def]
      exact min_eq_left hsat
    rw [hQeq]
    have hident : (((α * (Nat.choose K (t + 1) : ℝ)) /
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ))) / α) *
        (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
          (Nat.choose K t : ℝ)) =
        (Nat.choose K (t + 1) : ℝ) / (Nat.choose K t : ℝ) := by
      field_simp [ne_of_gt hα0, ne_of_gt hden, ne_of_gt hCt_pos]
    rw [hident, ← tMAN_mul_choose ht, mul_div_cancel_right₀ _ (ne_of_gt hCt_pos)]
  · push Not at hsat
    right; left
    rw [twoTypeOptQuality_def]
    exact min_eq_right (le_of_lt hsat)

/-- **Corollary 1 (Optimality, Equation (12))**: `twoTypeOptQuality K t w α` is the largest
quality `Q ∈ [0, 1]` whose two-type delivery time does not exceed `T_MAN`. -/
theorem corollary_max_quality_optimal {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    {α Q : ℝ} (hα0 : 0 < α) (hQ1 : Q ≤ 1)
    (hdelay : twoTypeDeliveryTime K t w α Q ≤ tMAN K t) :
    Q ≤ twoTypeOptQuality K t w α := by
  rw [twoTypeOptQuality_def]
  refine le_min ?_ hQ1
  have hden := choose_sub_choose_cast_pos hw1 (le_of_lt hwK) ht
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [twoTypeDeliveryTime_def, max_le_iff] at hdelay
  rw [le_div_iff₀ hden]
  have hpos : (0 : ℝ) < α * (Nat.choose K t : ℝ) := mul_pos hα0 hCt_pos
  have hmul : Q * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) ≤
      tMAN K t * (α * (Nat.choose K t : ℝ)) := by
    rw [← div_le_iff₀ hpos]
    calc
      (Q * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ))) /
          (α * (Nat.choose K t : ℝ))
        = (Q / α) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
            (Nat.choose K t : ℝ)) := by ring
      _ ≤ tMAN K t := hdelay.1
  have hrew : tMAN K t * (α * (Nat.choose K t : ℝ)) = α * (Nat.choose K (t + 1) : ℝ) := by
    rw [← tMAN_mul_choose ht]
    ring
  linarith

/-- **Corollary 1 (Optimality via `deliveryTime`, Eq. (12))**: `twoTypeOptQuality K t w α`
is the largest degraded-user quality `Q ∈ [0, 1]` whose achievable `deliveryTime` does not exceed
`T_MAN`. -/
theorem corollary_max_quality_optimal_deliveryTime {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K)
    (ht : t < K) {α Q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hdelay :
      let _ : NeZero K := ⟨by omega⟩
      deliveryTime K t (twoTypeChannelParams K w hw1 hwK α hα0 hα1)
        (twoTypeQualityProfile K w hwK Q hQ0 hQ1) ≤ tMAN K t) :
    Q ≤ twoTypeOptQuality K t w α := by
  let _ : NeZero K := ⟨by omega⟩
  have htwo : twoTypeDeliveryTime K t w α Q ≤ tMAN K t := by
    rw [twoTypeDeliveryTime_def]
    refine max_le ?_ le_rfl
    let uw : Fin K := ⟨w - 1, by omega⟩
    have huw : uw.1 < w := by dsimp [uw]; omega
    have hidx : K - (uw.1 + 1) = K - w := by dsimp [uw]; omega
    have hterm := twoType_term_of_lt (t := t) hw1 hwK hα0 hα1 hQ0 hQ1 huw
    rw [hidx] at hterm
    rw [← hterm]
    exact le_trans (term_le_deliveryTime K t _ _ uw) hdelay
  exact corollary_max_quality_optimal hw1 hwK ht hα0 hQ1 htwo

/-- **Corollary 1 (Strict Quality Boost over Baseline `Q = α`)**: Whenever `w + t < K` and
`α < 1`, the optimal degraded-user quality `Q⋆` strictly exceeds the channel strength `α`. -/
theorem corollary_max_quality_gt_baseline {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w < K) (ht : t < K)
    (hwt : w + t < K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α < twoTypeOptQuality K t w α := by
  rw [twoTypeOptQuality_def]
  refine lt_min ?_ hα1
  have hden := choose_sub_choose_cast_pos hw1 (le_of_lt hwK) ht
  rw [lt_div_iff₀ hden]
  have hrem_pos : (0 : ℝ) < (Nat.choose (K - w) (t + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  nlinarith

/-! ## Section III & Appendix A: Baseline Quality Guarantee (Corollary 2, Equation (13)) -/

/-- Baseline quality allocation `Q_k = α_k` matching each user's normalized channel strength
(Section II and Corollary 2). -/
@[nolint defsWithUnderscore]
def baselineQuality {K : ℕ} (ch : ChannelParams K) : QualityProfile K where
  Q := ch.α
  Q_nonneg k := le_of_lt (ch.α_pos k)
  Q_le_one k := ch.α_le_one k
  Q_mono := ch.α_mono

@[simp]
theorem baselineQuality_Q {K : ℕ} (ch : ChannelParams K) (k : Fin K) :
    (baselineQuality ch).Q k = ch.α k := by
  unfold baselineQuality
  rfl

/-- **Corollary 2 (Bound on Minimum Achievable Quality, Equation (13), Appendix A)**: Assigning
`Q_k = α_k` yields a delivery time no larger than the non-degraded Maddah-Ali–Niesen delay
`T_MAN`. -/
theorem corollary_alpha_guarantee {K t : ℕ} (ht : t < K) (ch : ChannelParams K) :
    let _ : NeZero K := ⟨by omega⟩
    deliveryTime K t ch (baselineQuality ch) ≤ tMAN K t := by
  let _ : NeZero K := ⟨by omega⟩
  rw [deliveryTime_le_iff]
  intro n
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hαn_pos : 0 < ch.α n := ch.α_pos n
  have hload : cumulLoad K t (baselineQuality ch) n ≤
      ch.α n * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
    refine cumulLoad_le_of_forall_le _ n fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt _ (by omega), baselineQuality_Q]
    exact ch.α_mono (Fin.mk_le_mk.mpr (by omega))
  have hle_tman : cumulLoad K t (baselineQuality ch) n ≤
      tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
    have hmul : ch.α n * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) ≤
        ch.α n * (Nat.choose K (t + 1) : ℝ) := by nlinarith
    have hrew : ch.α n * (Nat.choose K (t + 1) : ℝ) =
        tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
      rw [← tMAN_mul_choose ht]
      ring
    linarith
  exact (div_le_iff₀ (mul_pos hαn_pos hCt_pos)).mpr hle_tman

/-! ## Section III & Appendix B: Max-Min Quality Allocation (Corollary 3, Equations (14)–(15)) -/

/-- Minimum worst-user quality guarantee `Q̂` at target delay `T_MAN` (Equation (15) and
Appendix B, Equation (26)). -/
@[nolint defsWithUnderscore]
noncomputable def maxMinQualityScalar (K t : ℕ) (ch : ChannelParams K) [NeZero K] : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty fun w : Fin K =>
    (ch.α w * (Nat.choose K (t + 1) : ℝ)) /
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ))

theorem maxMinQualityScalar_def (K t : ℕ) (ch : ChannelParams K) [NeZero K] :
    maxMinQualityScalar K t ch =
      Finset.inf' Finset.univ Finset.univ_nonempty fun w : Fin K =>
        (ch.α w * (Nat.choose K (t + 1) : ℝ)) /
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)) := by
  unfold maxMinQualityScalar
  rfl

/-- `maxMinQualityScalar` is bounded above by `1` for all `K, t`. -/
theorem maxMinQualityScalar_le_one (K t : ℕ) (ch : ChannelParams K) [NeZero K] :
    maxMinQualityScalar K t ch ≤ 1 := by
  let wLast : Fin K := ⟨K - 1, Nat.sub_lt (NeZero.pos K) zero_lt_one⟩
  have hle := Finset.inf'_le
    (fun w : Fin K => (ch.α w * (Nat.choose K (t + 1) : ℝ)) /
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)))
    (Finset.mem_univ wLast)
  have hidx : K - (wLast.1 + 1) = 0 := by
    have hK := NeZero.pos K
    dsimp [wLast]
    omega
  rw [maxMinQualityScalar_def]
  refine le_trans hle ?_
  rw [hidx, Nat.choose_zero_succ, Nat.cast_zero, sub_zero]
  by_cases hC : (Nat.choose K (t + 1) : ℝ) = 0
  · simp [hC]
  · rw [mul_div_cancel_right₀ _ hC]
    exact ch.α_le_one wLast

/-- Max-min quality profile `Q_k = max {α_k, Q̂}` (Corollary 3, Equation (14)). -/
@[nolint defsWithUnderscore]
noncomputable def maxMinQualityProfile (K t : ℕ) (ch : ChannelParams K) [NeZero K] :
    QualityProfile K where
  Q k := max (ch.α k) (maxMinQualityScalar K t ch)
  Q_nonneg k := le_max_of_le_left (le_of_lt (ch.α_pos k))
  Q_le_one k := max_le (ch.α_le_one k) (maxMinQualityScalar_le_one K t ch)
  Q_mono _ _ hk := max_le_max (ch.α_mono hk) le_rfl

@[simp]
theorem maxMinQualityProfile_Q (K t : ℕ) (ch : ChannelParams K) [NeZero K] (k : Fin K) :
    (maxMinQualityProfile K t ch).Q k = max (ch.α k) (maxMinQualityScalar K t ch) := by
  unfold maxMinQualityProfile
  rfl

/-- **Corollary 3 (Delay Achievement, Equations (14)–(15), Appendix B)**: The max-min quality
allocation `Q_k = max {α_k, Q̂}` achieves exact delivery time `T_MAN`. -/
theorem corollary_maxMin_delay {K t : ℕ} (ht : t < K) (ch : ChannelParams K) [NeZero K] :
    deliveryTime K t ch (maxMinQualityProfile K t ch) = tMAN K t := by
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine le_antisymm ?_ ?_
  · rw [deliveryTime_le_iff]
    intro n
    have hαn_pos : 0 < ch.α n := ch.α_pos n
    have hden_n := choose_sub_choose_cast_pos (by omega : 1 ≤ n.1 + 1) (by omega) ht
    by_cases hcase : maxMinQualityScalar K t ch ≤ ch.α n
    · have hload : cumulLoad K t (maxMinQualityProfile K t ch) n ≤
          ch.α n * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
        refine cumulLoad_le_of_forall_le _ n fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [qualityAt_of_lt _ (by omega), maxMinQualityProfile_Q]
        exact max_le (ch.α_mono (Fin.mk_le_mk.mpr (by omega))) hcase
      have hle_tman : cumulLoad K t (maxMinQualityProfile K t ch) n ≤
          tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
        have hnonneg : (0 : ℝ) ≤ (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ) := Nat.cast_nonneg _
        have hmul : ch.α n *
            ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) ≤
            ch.α n * (Nat.choose K (t + 1) : ℝ) := by nlinarith
        have hrew : ch.α n * (Nat.choose K (t + 1) : ℝ) =
            tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
          rw [← tMAN_mul_choose ht]
          ring
        linarith
      exact (div_le_iff₀ (mul_pos hαn_pos hCt_pos)).mpr hle_tman
    · push Not at hcase
      have hload : cumulLoad K t (maxMinQualityProfile K t ch) n ≤
          maxMinQualityScalar K t ch *
            ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
        refine cumulLoad_le_of_forall_le _ n fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [qualityAt_of_lt _ (by omega), maxMinQualityProfile_Q]
        exact max_le (le_trans (ch.α_mono (Fin.mk_le_mk.mpr (by omega))) (le_of_lt hcase)) le_rfl
      have hinf_n : maxMinQualityScalar K t ch ≤
          (ch.α n * (Nat.choose K (t + 1) : ℝ)) /
            ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) := by
        rw [maxMinQualityScalar_def]
        exact Finset.inf'_le _ (Finset.mem_univ n)
      have hmul : maxMinQualityScalar K t ch *
          ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (n.1 + 1)) (t + 1) : ℝ)) ≤
          ch.α n * (Nat.choose K (t + 1) : ℝ) := (le_div_iff₀ hden_n).mp hinf_n
      have hrew : ch.α n * (Nat.choose K (t + 1) : ℝ) =
          tMAN K t * (ch.α n * (Nat.choose K t : ℝ)) := by
        rw [← tMAN_mul_choose ht]
        ring
      exact (div_le_iff₀ (mul_pos hαn_pos hCt_pos)).mpr (by linarith)
  · obtain ⟨wOpt, _, hwOpt⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun w : Fin K => (ch.α w * (Nat.choose K (t + 1) : ℝ)) /
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)))
    rw [← maxMinQualityScalar_def] at hwOpt
    have hden_w := choose_sub_choose_cast_pos (by omega : 1 ≤ wOpt.1 + 1) (by omega) ht
    have hαw_pos : 0 < ch.α wOpt := ch.α_pos wOpt
    have hload_ge : maxMinQualityScalar K t ch *
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (wOpt.1 + 1)) (t + 1) : ℝ)) ≤
        cumulLoad K t (maxMinQualityProfile K t ch) wOpt := by
      rw [cumulLoad_def, ← sum_choose_shifted_real (by omega) t, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [qualityAt_of_lt _ (by omega), maxMinQualityProfile_Q]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    have hmul_eq : maxMinQualityScalar K t ch *
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (wOpt.1 + 1)) (t + 1) : ℝ)) =
        ch.α wOpt * (Nat.choose K (t + 1) : ℝ) := by
      rw [hwOpt, div_mul_cancel₀ _ (ne_of_gt hden_w)]
    have hterm_ge : tMAN K t ≤
        cumulLoad K t (maxMinQualityProfile K t ch) wOpt /
          (ch.α wOpt * (Nat.choose K t : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hαw_pos hCt_pos)]
      have hrew : tMAN K t * (ch.α wOpt * (Nat.choose K t : ℝ)) =
          ch.α wOpt * (Nat.choose K (t + 1) : ℝ) := by
        rw [← tMAN_mul_choose ht]
        ring
      linarith
    exact le_trans hterm_ge (term_le_deliveryTime K t ch (maxMinQualityProfile K t ch) wOpt)

/-- **Corollary 3 (Max-Min Optimality, Appendix B)**: For every feasible quality allocation `Q`
achieving delivery time at most `T_MAN`, the worst-user quality `Q_1` cannot exceed any user's
quality under `maxMinQualityProfile`. -/
theorem corollary_maxMin_optimal {K t : ℕ} (ht : t < K) (ch : ChannelParams K) [NeZero K]
    (Q : QualityProfile K) (hQ : deliveryTime K t ch Q ≤ tMAN K t) (k : Fin K) :
    Q.Q ⟨0, NeZero.pos K⟩ ≤ (maxMinQualityProfile K t ch).Q k := by
  rw [maxMinQualityProfile_Q]
  refine le_max_of_le_right ?_
  rw [maxMinQualityScalar_def, Finset.le_inf'_iff]
  intro w _
  have hden := choose_sub_choose_cast_pos (by omega : 1 ≤ w.1 + 1) (by omega) ht
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [le_div_iff₀ hden]
  have hload_ge : Q.Q ⟨0, NeZero.pos K⟩ *
      ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)) ≤
      cumulLoad K t Q w := by
    rw [cumulLoad_def, ← sum_choose_shifted_real (by omega) t, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt Q (by omega)]
    exact mul_le_mul_of_nonneg_right (Q.Q_mono (Fin.mk_le_mk.mpr (Nat.zero_le j)))
      (Nat.cast_nonneg _)
  have hw := (deliveryTime_le_iff.mp hQ) w
  have hload_le : cumulLoad K t Q w ≤ ch.α w * (Nat.choose K (t + 1) : ℝ) := by
    have hmul := (div_le_iff₀ (mul_pos (ch.α_pos w) hCt_pos)).mp hw
    have hrew : tMAN K t * (ch.α w * (Nat.choose K t : ℝ)) =
        ch.α w * (Nat.choose K (t + 1) : ℝ) := by
      rw [← tMAN_mul_choose ht]
      ring
    linarith
  exact le_trans hload_ge hload_le

/-! ## Section III: Proportional Fairness Quality Scaling (Corollary 4, Equation (16)) -/

/-- Proportionally fair quality allocation `Q_k(β) = min {β · α_k, 1}` for scaling factor `β ≥ 0`
(Section III, Corollary 4, Equation (16), and Section V-A). -/
@[nolint defsWithUnderscore]
def scaledFairQuality {K : ℕ} (ch : ChannelParams K) (β : ℝ) (hβ : 0 ≤ β) :
    QualityProfile K where
  Q k := min (β * ch.α k) 1
  Q_nonneg k := le_min (mul_nonneg hβ (le_of_lt (ch.α_pos k))) zero_le_one
  Q_le_one _ := min_le_right _ _
  Q_mono _ _ hk := min_le_min (mul_le_mul_of_nonneg_left (ch.α_mono hk) hβ) le_rfl

@[simp]
theorem scaledFairQuality_Q {K : ℕ} (ch : ChannelParams K) (β : ℝ) (hβ : 0 ≤ β) (k : Fin K) :
    (scaledFairQuality ch β hβ).Q k = min (β * ch.α k) 1 := by
  unfold scaledFairQuality
  rfl

/-- At `β = 1`, `scaledFairQuality` coincides with the baseline quality allocation `Q_k = α_k`. -/
theorem scaledFairQuality_one_eq_baseline {K : ℕ} (ch : ChannelParams K) :
    scaledFairQuality ch 1 zero_le_one = baselineQuality ch := by
  ext k
  simp [one_mul, min_eq_left (ch.α_le_one k)]

/-- Scaling channel qualities by `β ≥ 0` scales the achievable delivery time by at most
`β * T_MAN`. -/
theorem deliveryTime_scaledFairQuality_le {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {β : ℝ} (hβ : 0 ≤ β) :
    let _ : NeZero K := ⟨by omega⟩
    deliveryTime K t ch (scaledFairQuality ch β hβ) ≤ β * tMAN K t := by
  let _ : NeZero K := ⟨by omega⟩
  rw [deliveryTime_le_iff]
  intro w
  have hCt_pos : (0 : ℝ) < (Nat.choose K t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hαw_pos : 0 < ch.α w := ch.α_pos w
  have hload : cumulLoad K t (scaledFairQuality ch β hβ) w ≤
      β * cumulLoad K t (baselineQuality ch) w := by
    rw [cumulLoad_def, cumulLoad_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt _ (by omega), qualityAt_of_lt _ (by omega),
      scaledFairQuality_Q, baselineQuality_Q]
    have hmin : min (β * ch.α ⟨j, by omega⟩) 1 ≤ β * ch.α ⟨j, by omega⟩ := min_le_left _ _
    calc
      min (β * ch.α ⟨j, by omega⟩) 1 * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)
        ≤ (β * ch.α ⟨j, by omega⟩) * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) :=
          mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)
      _ = β * (ch.α ⟨j, by omega⟩ * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)) := by ring
  have hbase := (deliveryTime_le_iff.mp (corollary_alpha_guarantee ht ch)) w
  calc
    cumulLoad K t (scaledFairQuality ch β hβ) w / (ch.α w * (Nat.choose K t : ℝ))
      ≤ (β * cumulLoad K t (baselineQuality ch) w) / (ch.α w * (Nat.choose K t : ℝ)) :=
        div_le_div_of_nonneg_right hload (le_of_lt (mul_pos hαw_pos hCt_pos))
    _ = β * (cumulLoad K t (baselineQuality ch) w / (ch.α w * (Nat.choose K t : ℝ))) := by ring
    _ ≤ β * tMAN K t := mul_le_mul_of_nonneg_left hbase hβ

/-- **Corollary 4 (Proportional Fairness Guarantee, Equation (16))**: For any target delivery
time `T_tar ≥ T_MAN`, the proportionally fair allocation `Q_k(β) = min {β · α_k, 1}` is
attainable at `β = 1` (recovering `baselineQuality`) and for every `β ≥ 1` satisfying
`β · T_MAN ≤ T_tar`. -/
theorem corollary_fairness_guarantee {K t : ℕ} (ht : t < K) (ch : ChannelParams K)
    {T_tar : ℝ} (hT : tMAN K t ≤ T_tar) :
    let _ : NeZero K := ⟨by omega⟩
    scaledFairQuality ch 1 zero_le_one = baselineQuality ch ∧
      deliveryTime K t ch (scaledFairQuality ch 1 zero_le_one) ≤ T_tar ∧
      ∀ {β : ℝ} (hβ1 : 1 ≤ β), β * tMAN K t ≤ T_tar →
        deliveryTime K t ch (scaledFairQuality ch β (le_trans zero_le_one hβ1)) ≤ T_tar := by
  let _ : NeZero K := ⟨by omega⟩
  refine ⟨scaledFairQuality_one_eq_baseline ch, ?_, ?_⟩
  · rw [scaledFairQuality_one_eq_baseline]
    exact le_trans (corollary_alpha_guarantee ht ch) hT
  · intro β hβ1 hβT
    exact le_trans (deliveryTime_scaledFairQuality_le ht ch (le_trans zero_le_one hβ1)) hβT

end Papers.arxiv_2403_01558

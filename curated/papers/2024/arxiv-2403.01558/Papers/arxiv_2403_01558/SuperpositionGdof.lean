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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_01558.Defs

public section

namespace Papers.arxiv_2403_01558

open Finset Filter

/-!
# Superposition Coding Power Allocation, GDoF Rate Limits, and Achievable GNDT

This module formalizes the superposition-coding power allocation, successive interference
cancellation (SIC) / treating interference as noise (TIN) rate analysis, Generalized Degrees of
Freedom (GDoF) rate limit, and Generalized Normalized Delivery Time (GNDT) achievability from:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1` (Sections II-A, IV-B, IV-C, IV-D, and Theorem 1 `theGeneralCase`).

All proofs are constructive under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

/-! ## Cumulative vs. Sub-Signal Information Loads -/

/-- Shifted Hockey-stick sum derived directly from `hockeyStick_Ico` for `w ≤ M`. -/
private theorem hockeyStick_shifted_Ico {M w : ℕ} (hw : w ≤ M) (s : ℕ) :
    ∑ j ∈ Finset.range w, Nat.choose (M - w + j) s =
      Nat.choose M (s + 1) - Nat.choose (M - w) (s + 1) := by
  cases w with
  | zero => simp
  | succ w' =>
    have hreidx : ∑ j ∈ Finset.range (w' + 1), Nat.choose (M - (w' + 1) + j) s =
        ∑ k ∈ Finset.Ico (M - (w' + 1)) M, Nat.choose k s := by
      refine Finset.sum_bij (fun j _ => M - (w' + 1) + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k - (M - (w' + 1)), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreidx]
    cases M with
    | zero => omega
    | succ M' => exact hockeyStick_Ico (by omega : M' + 1 - (w' + 1) ≤ M' + 1) s

/-- One-step difference identity relating cumulative information loads `L_k(Q)` to sub-signal
loads `ℓ_k(Q)` (`L_k(Q) - L_{k-1}(Q) = ℓ_k(Q)` with `L_0(Q) = 0`), proved directly from
`hockeyStick_Ico` and Pascal's identity. -/
theorem cumulLoad_sub_prev_eq_subsignalLoad {K t : ℕ} (Q : QualityProfile K) (k : Fin K) :
    cumulLoad K t Q k -
        (if hk : 0 < k.1 then cumulLoad K t Q ⟨k.1 - 1, by omega⟩ else 0) =
      subsignalLoad K t Q k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rcases k with ⟨_ | w, hk⟩
    · simp [cumulLoad_zero, subsignalLoad_zero]
    · simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, subsignalLoad_t_zero]
      rw [cumulLoad_def, cumulLoad_def, Finset.sum_range_succ, qualityAt_of_lt Q hk]
      simp
  · rcases k with ⟨_ | w, hk⟩
    · simp [cumulLoad_zero, subsignalLoad_zero]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
      rw [cumulLoad_def, cumulLoad_def, subsignalLoad_def]
      simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, qualityLayer_succ,
        ite_eq_left (by omega : 1 ≤ s + 1), Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      have hlast : qualityAt Q (w + 1) * (Nat.choose (K - (w + 1 + 1) + (w + 1)) (s + 1) : ℝ) =
          Q.Q ⟨w + 1, hk⟩ * (Nat.choose (K - 1) (s + 1) : ℝ) := by
        rw [qualityAt_of_lt Q hk]
        have hidx : K - (w + 1 + 1) + (w + 1) = K - 1 := by omega
        rw [hidx]
      rw [hlast]
      have hdiff :
          ∑ j ∈ Finset.range (w + 1),
              qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) (s + 1) : ℝ) -
            ∑ j ∈ Finset.range (w + 1),
              qualityAt Q j * (Nat.choose (K - (w + 1) + j) (s + 1) : ℝ) =
          -(∑ j ∈ Finset.range (w + 1),
              qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) s : ℝ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hpas : Nat.choose (K - (w + 1) + j) (s + 1) =
            Nat.choose (K - (w + 1 + 1) + j) s + Nat.choose (K - (w + 1 + 1) + j) (s + 1) := by
          have hstep : K - (w + 1) + j = (K - (w + 1 + 1) + j) + 1 := by omega
          rw [hstep, Nat.choose_succ_succ]
        have hpasR : (Nat.choose (K - (w + 1) + j) (s + 1) : ℝ) =
            (Nat.choose (K - (w + 1 + 1) + j) s : ℝ) +
              (Nat.choose (K - (w + 1 + 1) + j) (s + 1) : ℝ) := by exact_mod_cast hpas
        rw [hpasR]; ring
      have hico :
          ∑ i ∈ Finset.Ico 1 (w + 1),
              (Q.Q ⟨w, by omega⟩ - qualityAt Q (i - 1)) *
                (Nat.choose (K - (w + 1 + 1) + i - 1) s : ℝ) =
            Q.Q ⟨w, by omega⟩ *
                ((Nat.choose (K - 2) (s + 1) : ℝ) - (Nat.choose (K - (w + 1 + 1)) (s + 1) : ℝ)) -
              ∑ j ∈ Finset.range w,
                qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) s : ℝ) := by
        have hreindex :
            ∑ i ∈ Finset.Ico 1 (w + 1),
                (Q.Q ⟨w, by omega⟩ - qualityAt Q (i - 1)) *
                  (Nat.choose (K - (w + 1 + 1) + i - 1) s : ℝ) =
              ∑ j ∈ Finset.range w,
                (Q.Q ⟨w, by omega⟩ - qualityAt Q j) *
                  (Nat.choose (K - (w + 1 + 1) + j) s : ℝ) := by
          refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi
            have hidx : K - (w + 1 + 1) + i - 1 = K - (w + 1 + 1) + (i - 1) := by omega
            rw [hidx]
        rw [hreindex]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hhs : ∑ j ∈ Finset.range w, Nat.choose (K - (w + 1 + 1) + j) s =
            Nat.choose (K - 2) (s + 1) - Nat.choose (K - (w + 1 + 1)) (s + 1) := by
          have hidx : ∀ j, K - (w + 1 + 1) + j = (K - 2) - w + j := fun j => by omega
          simp_rw [hidx]
          have hres := hockeyStick_shifted_Ico (M := K - 2) (w := w) (by omega) s
          have hsub : K - (w + 1 + 1) = K - 2 - w := by omega
          rw [hsub]; exact hres
        have hhsR : (∑ j ∈ Finset.range w, (Nat.choose (K - (w + 1 + 1) + j) s : ℝ)) =
            (Nat.choose (K - 2) (s + 1) : ℝ) - (Nat.choose (K - (w + 1 + 1)) (s + 1) : ℝ) := by
          have hle : Nat.choose (K - (w + 1 + 1)) (s + 1) ≤ Nat.choose (K - 2) (s + 1) :=
            Nat.choose_le_choose (s + 1) (by omega)
          rw [← Nat.cast_sum, hhs, Nat.cast_sub hle]
        rw [hhsR]
      have hpasTop : (Nat.choose (K - 1) (s + 1) : ℝ) =
          (Nat.choose (K - 2) s : ℝ) + (Nat.choose (K - 2) (s + 1) : ℝ) := by
        have hnat : Nat.choose (K - 1) (s + 1) =
            Nat.choose (K - 2) s + Nat.choose (K - 2) (s + 1) := by
          have hstep : K - 1 = (K - 2) + 1 := by omega
          rw [hstep, Nat.choose_succ_succ]
        exact_mod_cast hnat
      have hsumLast :
          ∑ j ∈ Finset.range (w + 1), qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) s : ℝ) =
            (∑ j ∈ Finset.range w, qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) s : ℝ)) +
              Q.Q ⟨w, by omega⟩ * (Nat.choose (K - 2) s : ℝ) := by
        rw [Finset.sum_range_succ, qualityAt_of_lt Q (by omega)]
        have hidx : K - (w + 1 + 1) + w = K - 2 := by omega
        rw [hidx]
      calc
        ∑ j ∈ Finset.range (w + 1), qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) (s + 1) : ℝ) +
            Q.Q ⟨w + 1, hk⟩ * (Nat.choose (K - 1) (s + 1) : ℝ) -
          ∑ j ∈ Finset.range (w + 1), qualityAt Q j * (Nat.choose (K - (w + 1) + j) (s + 1) : ℝ)
          = Q.Q ⟨w + 1, hk⟩ * (Nat.choose (K - 1) (s + 1) : ℝ) +
              (∑ j ∈ Finset.range (w + 1),
                  qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) (s + 1) : ℝ) -
                ∑ j ∈ Finset.range (w + 1),
                  qualityAt Q j * (Nat.choose (K - (w + 1) + j) (s + 1) : ℝ)) := by ring
        _ = (Q.Q ⟨w + 1, hk⟩ - Q.Q ⟨w, by omega⟩) * (Nat.choose (K - 1) (s + 1) : ℝ) +
              (Q.Q ⟨w, by omega⟩ * (Nat.choose (K - (w + 1 + 1)) (s + 1) : ℝ) +
                ∑ i ∈ Finset.Ico 1 (w + 1),
                  (Q.Q ⟨w, by omega⟩ - qualityAt Q (i - 1)) *
                    (Nat.choose (K - (w + 1 + 1) + i - 1) s : ℝ)) := by
            rw [hdiff, hico, hsumLast, hpasTop]; ring

/-- Monotonicity of cumulative information loads `L_w(Q)` with respect to user index `w`. -/
theorem cumulLoad_mono (K t : ℕ) (Q : QualityProfile K) : Monotone (cumulLoad K t Q) := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < K),
      cumulLoad K t Q ⟨i, by omega⟩ ≤ cumulLoad K t Q ⟨i + 1, hi⟩ := by
    intro i hi
    have hdiff := cumulLoad_sub_prev_eq_subsignalLoad (t := t) Q ⟨i + 1, hi⟩
    simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel] at hdiff
    linarith [subsignalLoad_nonneg K t Q ⟨i + 1, hi⟩]
  rintro ⟨w₁, hw₁K⟩ ⟨w₂, hw₂K⟩ hw
  simp only [Fin.mk_le_mk] at hw
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega) (by omega)) (hstep (w₁ + d) hw₂K)

/-! ## Bottleneck User Selection -/

/-- Bottleneck user `w* ∈ Fin K` maximizing the normalized load-to-strength ratio
`L_k(Q) / α_k`. -/
@[nolint defsWithUnderscore]
noncomputable def bottleneckUser (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] : Fin K :=
  Classical.choose <|
    Finset.exists_max_image Finset.univ (fun k : Fin K => cumulLoad K t Q k / ch.α k)
      Finset.univ_nonempty

/-- Every user's load-to-strength ratio `L_k(Q) / α_k` is bounded above by that of the
bottleneck user `w*`. -/
theorem cumulLoad_div_α_le_bottleneck (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (k : Fin K) :
    cumulLoad K t Q k / ch.α k ≤
      cumulLoad K t Q (bottleneckUser K t ch Q) / ch.α (bottleneckUser K t ch Q) :=
  (Classical.choose_spec <|
    Finset.exists_max_image Finset.univ (fun u : Fin K => cumulLoad K t Q u / ch.α u)
      Finset.univ_nonempty).2 k (Finset.mem_univ k)

/-- The achievable delivery time `T(K, γ, Q, α)` is attained at the bottleneck user `w*`. -/
theorem bottleneckUser_spec (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] :
    deliveryTime K t ch Q =
      cumulLoad K t Q (bottleneckUser K t ch Q) /
        (ch.α (bottleneckUser K t ch Q) * (Nat.choose K t : ℝ)) := by
  set w := bottleneckUser K t ch Q
  apply le_antisymm
  · rw [deliveryTime_le_iff]
    intro k
    have hle := cumulLoad_div_α_le_bottleneck K t ch Q k
    have hC : (0 : ℝ) ≤ (Nat.choose K t : ℝ) := Nat.cast_nonneg _
    rw [← div_div, ← div_div]
    exact div_le_div_of_nonneg_right hle hC
  · exact term_le_deliveryTime K t ch Q w

/-! ## Superposition Power Exponents and Power Allocation -/

/-- Power allocation exponent `π_n = (L_n(Q) / L_{w*}(Q)) * α_{w*}` for sub-signal `n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def powerExponent (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (n : Fin K) : ℝ :=
  let w := bottleneckUser K t ch Q
  (cumulLoad K t Q n / cumulLoad K t Q w) * ch.α w

theorem powerExponent_def (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (n : Fin K) :
    powerExponent K t ch Q n =
      (cumulLoad K t Q n / cumulLoad K t Q (bottleneckUser K t ch Q)) *
        ch.α (bottleneckUser K t ch Q) := rfl

/-- Preceding power exponent `π_{n-1}`, with boundary value `π_0 = 0` at `n = 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def prevPowerExponent (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (n : Fin K) : ℝ :=
  if h : 0 < n.1 then powerExponent K t ch Q ⟨n.1 - 1, by omega⟩ else 0

@[simp]
theorem prevPowerExponent_zero (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] :
    prevPowerExponent K t ch Q 0 = 0 := rfl

@[simp]
theorem prevPowerExponent_succ (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (i : ℕ) (hi : i + 1 < K) :
    prevPowerExponent K t ch Q ⟨i + 1, hi⟩ = powerExponent K t ch Q ⟨i, by omega⟩ := rfl

/-- Transmit power `P_n(P) = P^{-π_{n-1}} - P^{-π_n}` allocated to sub-signal `x_n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def subsignalPower (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (n : Fin K) (P : ℝ) : ℝ :=
  P ^ (-prevPowerExponent K t ch Q n) - P ^ (-powerExponent K t ch Q n)

theorem subsignalPower_def (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (n : Fin K) (P : ℝ) :
    subsignalPower K t ch Q n P =
      P ^ (-prevPowerExponent K t ch Q n) - P ^ (-powerExponent K t ch Q n) := rfl

/-- Non-negativity of the superposition power exponents `π_n ≥ 0`. -/
theorem powerExponent_nonneg (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (n : Fin K) :
    0 ≤ powerExponent K t ch Q n := by
  rw [powerExponent_def]
  exact mul_nonneg (div_nonneg (cumulLoad_nonneg K t Q n) (cumulLoad_nonneg K t Q _))
    (le_of_lt (ch.α_pos _))

/-- Non-negativity of the preceding power exponents `π_{n-1} ≥ 0`. -/
theorem prevPowerExponent_nonneg (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (n : Fin K) :
    0 ≤ prevPowerExponent K t ch Q n := by
  unfold prevPowerExponent
  split_ifs with h
  · exact powerExponent_nonneg K t ch Q ⟨n.1 - 1, by omega⟩
  · exact le_rfl

/-- Monotonicity of power exponents `π_n` across sub-signal indices. -/
theorem powerExponent_mono (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] :
    Monotone (powerExponent K t ch Q) := by
  intro n₁ n₂ hn
  rw [powerExponent_def, powerExponent_def]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (cumulLoad_mono K t Q hn) (cumulLoad_nonneg K t Q _))
    (le_of_lt (ch.α_pos _))

/-- Ordering `π_{n-1} ≤ π_n` between consecutive power exponents. -/
theorem prevPowerExponent_le_powerExponent (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (n : Fin K) :
    prevPowerExponent K t ch Q n ≤ powerExponent K t ch Q n := by
  unfold prevPowerExponent
  split_ifs with h
  · exact powerExponent_mono K t ch Q (Fin.mk_le_mk.mpr (by omega))
  · exact powerExponent_nonneg K t ch Q n

/-- Decodability hierarchy: for every user `k` and sub-signal `n ≤ k`, `π_n ≤ α_k`. -/
theorem powerExponent_le_alpha (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (n k : Fin K) (hnk : n ≤ k) :
    powerExponent K t ch Q n ≤ ch.α k := by
  refine le_trans (powerExponent_mono K t ch Q hnk) ?_
  rw [powerExponent_def]
  set w := bottleneckUser K t ch Q
  rcases eq_or_lt_of_le (cumulLoad_nonneg K t Q w) with hzero | hpos
  · rw [← hzero, div_zero, zero_mul]
    exact le_of_lt (ch.α_pos k)
  · have hbot := cumulLoad_div_α_le_bottleneck K t ch Q k
    have hcross : cumulLoad K t Q k * ch.α w ≤ cumulLoad K t Q w * ch.α k := by
      rwa [div_le_div_iff₀ (ch.α_pos k) (ch.α_pos w)] at hbot
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith

/-- Non-negativity of each sub-signal power `P_n(P) ≥ 0` whenever `P ≥ 1`. -/
theorem subsignalPower_nonneg (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (n : Fin K) {P : ℝ} (hP : 1 ≤ P) :
    0 ≤ subsignalPower K t ch Q n P := by
  rw [subsignalPower_def, sub_nonneg]
  exact Real.rpow_le_rpow_of_exponent_le hP
    (neg_le_neg (prevPowerExponent_le_powerExponent K t ch Q n))

/-- Telescoping partial sum of sub-signal powers over the first `m + 1` sub-signals. -/
private theorem sum_range_subsignalPower (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (P : ℝ) (m : ℕ) (hm : m < K) :
    (∑ i ∈ Finset.range (m + 1),
        if hi : i < K then subsignalPower K t ch Q ⟨i, hi⟩ P else 0) =
      1 - P ^ (-powerExponent K t ch Q ⟨m, hm⟩) := by
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin K) = 0 := rfl
    rw [Finset.sum_range_one, dite_eq_left hm, subsignalPower_def, h0, prevPowerExponent_zero,
      neg_zero, Real.rpow_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm, subsignalPower_def,
      prevPowerExponent_succ]
    ring

/-- Telescoping total transmit power identity `∑_{n=1}^K P_n(P) = 1 - P^{-π_{K-1}}`. -/
theorem sum_subsignalPower_eq (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (P : ℝ) :
    (∑ n : Fin K, subsignalPower K t ch Q n P) =
      1 - P ^ (-powerExponent K t ch Q ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩) := by
  have hK : 0 < K := NeZero.pos K
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  have huniv : (∑ n : Fin (m + 1), subsignalPower (m + 1) t ch Q n P) =
      ∑ n : Fin (m + 1),
        if hi : n.1 < m + 1 then subsignalPower (m + 1) t ch Q ⟨n.1, hi⟩ P else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [dite_eq_left n.isLt]
  rw [huniv, Fin.sum_univ_eq_sum_range (fun i =>
    if hi : i < m + 1 then subsignalPower (m + 1) t ch Q ⟨i, hi⟩ P else 0) (m + 1),
    sum_range_subsignalPower (m + 1) t ch Q P m (by omega)]
  simp

/-- Total power constraint satisfaction `∑_{n=1}^K P_n(P) ≤ 1` for `P ≥ 1`. -/
theorem sum_subsignalPower_le_one (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] {P : ℝ} (hP : 1 ≤ P) :
    (∑ n : Fin K, subsignalPower K t ch Q n P) ≤ 1 := by
  rw [sum_subsignalPower_eq]
  have hrpow : 0 ≤ P ^ (-powerExponent K t ch Q ⟨K - 1, Nat.sub_lt (NeZero.pos K) Nat.one_pos⟩) :=
    Real.rpow_nonneg (by linarith) _
  linarith

/-- Exponent gap identity `π_n - π_{n-1} = (ℓ_n(Q) / L_{w*}(Q)) * α_{w*}`. -/
theorem powerExponent_sub_prev_eq {K t : ℕ} (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (n : Fin K) :
    powerExponent K t ch Q n - prevPowerExponent K t ch Q n =
      (subsignalLoad K t Q n / cumulLoad K t Q (bottleneckUser K t ch Q)) *
        ch.α (bottleneckUser K t ch Q) := by
  set w := bottleneckUser K t ch Q
  have hprev : prevPowerExponent K t ch Q n =
      ((if hk : 0 < n.1 then cumulLoad K t Q ⟨n.1 - 1, by omega⟩ else 0) /
          cumulLoad K t Q w) * ch.α w := by
    unfold prevPowerExponent
    split_ifs with h
    · rfl
    · simp
  rw [powerExponent_def, hprev, ← sub_mul, ← sub_div, cumulLoad_sub_prev_eq_subsignalLoad Q n]

/-! ## SIC / TIN Rate and Analytical GDoF Rate Limit -/

/-- Achievable rate `r_n(P) = log(1 + SNR_n(P))` of decoding a sub-signal with power exponents
`(π_prev, π_curr)` over a channel of strength `α` by treating weaker sub-signals as noise. -/
@[expose, nolint defsWithUnderscore] noncomputable def tinRate (α π_prev π_curr P : ℝ) : ℝ :=
  Real.log (1 + P ^ α * (P ^ (-π_prev) - P ^ (-π_curr)) / (1 + P ^ α * P ^ (-π_curr)))

theorem tinRate_def (α π_prev π_curr P : ℝ) :
    tinRate α π_prev π_curr P =
      Real.log (1 + P ^ α * (P ^ (-π_prev) - P ^ (-π_curr)) / (1 + P ^ α * P ^ (-π_curr))) := rfl

/-- Exact algebraic simplification `1 + SNR_n(P) = (1 + P^{α - π_prev}) / (1 + P^{α - π_curr})`
for `P > 0`. -/
private theorem one_add_sinr_eq {α π_prev π_curr P : ℝ} (hP : 0 < P) :
    1 + P ^ α * (P ^ (-π_prev) - P ^ (-π_curr)) / (1 + P ^ α * P ^ (-π_curr)) =
      (1 + P ^ (α - π_prev)) / (1 + P ^ (α - π_curr)) := by
  have h1 : P ^ α * P ^ (-π_prev) = P ^ (α - π_prev) := by
    rw [sub_eq_add_neg, Real.rpow_add hP]
  have h2 : P ^ α * P ^ (-π_curr) = P ^ (α - π_curr) := by
    rw [sub_eq_add_neg, Real.rpow_add hP]
  have hden : 1 + P ^ α * P ^ (-π_curr) ≠ 0 := by
    have : 0 < P ^ α * P ^ (-π_curr) := mul_pos (Real.rpow_pos_of_pos hP α)
      (Real.rpow_pos_of_pos hP (-π_curr))
    linarith
  rw [one_add_div hden, h2]
  congr 1
  calc
    1 + P ^ (α - π_curr) + P ^ α * (P ^ (-π_prev) - P ^ (-π_curr))
      = 1 + P ^ (α - π_curr) + P ^ α * P ^ (-π_prev) - P ^ α * P ^ (-π_curr) := by ring
    _ = 1 + P ^ (α - π_prev) := by rw [h1, h2]; ring

/-- Two-sided ratio bounds `(1/2) P^{π_curr - π_prev} ≤ (1 + P^{α - π_prev}) / (1 + P^{α - π_curr})`
and `(1 + P^{α - π_prev}) / (1 + P^{α - π_curr}) ≤ 2 P^{π_curr - π_prev}` for `P > 1`. -/
private theorem sinr_ratio_bounds {α π_prev π_curr P : ℝ} (hgamma : 0 < α - π_prev)
    (hbeta : 0 ≤ α - π_curr) (hP : 1 < P) :
    (1 / 2 : ℝ) * P ^ (π_curr - π_prev) ≤
        (1 + P ^ (α - π_prev)) / (1 + P ^ (α - π_curr)) ∧
      (1 + P ^ (α - π_prev)) / (1 + P ^ (α - π_curr)) ≤ 2 * P ^ (π_curr - π_prev) := by
  have hP0 : 0 < P := by linarith
  have hPg : 1 < P ^ (α - π_prev) := Real.one_lt_rpow hP hgamma
  have hPb : 1 ≤ P ^ (α - π_curr) := Real.one_le_rpow (le_of_lt hP) hbeta
  have hPb_pos : 0 < P ^ (α - π_curr) := by linarith
  have hPd_pos : 0 < P ^ (π_curr - π_prev) := Real.rpow_pos_of_pos hP0 _
  have hsplit : P ^ (α - π_prev) = P ^ (π_curr - π_prev) * P ^ (α - π_curr) := by
    rw [← Real.rpow_add hP0]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by linarith), hsplit]; nlinarith
  · rw [div_le_iff₀ (by linarith), hsplit]; nlinarith

/-- Analytical GDoF Rate Limit Theorem: whenever `0 ≤ π_prev < π_curr ≤ α`, the normalized
SIC/TIN rate satisfies `lim_{P → ∞} r_n(P) / log P = π_curr - π_prev`. -/
theorem tendsto_tinRate_div_log {α π_prev π_curr : ℝ} (h0 : 0 ≤ π_prev) (hlt : π_prev < π_curr)
    (hle : π_curr ≤ α) :
    Tendsto (fun P : ℝ => tinRate α π_prev π_curr P / Real.log P) atTop
      (nhds (π_curr - π_prev)) := by
  have halpha : 0 < α := by linarith
  have hgamma : 0 < α - π_prev := by linarith [halpha]
  have hbeta : 0 ≤ α - π_curr := by linarith
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h_upper : Tendsto (fun P : ℝ => Real.log 2 / Real.log P + (π_curr - π_prev)) atTop
      (nhds (π_curr - π_prev)) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
  have h_lower : Tendsto (fun P : ℝ => -Real.log 2 / Real.log P + (π_curr - π_prev)) atTop
      (nhds (π_curr - π_prev)) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos hP
    have hPd_pos : 0 < P ^ (π_curr - π_prev) := Real.rpow_pos_of_pos hP0 _
    have hlog_le : Real.log ((1 / 2 : ℝ) * P ^ (π_curr - π_prev)) ≤ tinRate α π_prev π_curr P := by
      rw [tinRate_def, one_add_sinr_eq hP0]
      exact Real.log_le_log (by positivity) (sinr_ratio_bounds hgamma hbeta hP).1
    rw [Real.log_mul (by norm_num) (ne_of_gt hPd_pos), Real.log_rpow hP0, one_div,
      Real.log_inv] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlogP)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogP)] at hdiv
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos hP
    have hPd_pos : 0 < P ^ (π_curr - π_prev) := Real.rpow_pos_of_pos hP0 _
    have hlog_le : tinRate α π_prev π_curr P ≤ Real.log (2 * P ^ (π_curr - π_prev)) := by
      rw [tinRate_def, one_add_sinr_eq hP0]
      exact Real.log_le_log (by positivity) (sinr_ratio_bounds hgamma hbeta hP).2
    rw [Real.log_mul (by norm_num) (ne_of_gt hPd_pos), Real.log_rpow hP0] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlogP)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogP)] at hdiv

/-- Finite-SNR SIC/TIN decoding rate `r_n(P)` of sub-signal `n` at receiver `k`. -/
@[expose, nolint defsWithUnderscore] noncomputable def userSubsignalTinRate (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (k n : Fin K) (P : ℝ) : ℝ :=
  tinRate (ch.α k) (prevPowerExponent K t ch Q n) (powerExponent K t ch Q n) P

theorem userSubsignalTinRate_def (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (k n : Fin K) (P : ℝ) :
    userSubsignalTinRate K t ch Q k n P =
      tinRate (ch.α k) (prevPowerExponent K t ch Q n) (powerExponent K t ch Q n) P := rfl

/-- GDoF decoding rate `R_n = (ℓ_n(Q) / L_{w*}(Q)) * α_{w*}` of any active sub-signal `n ≤ k` at
receiver `k`. -/
theorem tendsto_userSubsignalTinRate_div_log {K t : ℕ} (ch : ChannelParams K)
    {Q : QualityProfile K} [NeZero K] (htK : t < K) (hQ : IsPositiveQuality Q)
    {k n : Fin K} (hnk : n ≤ k) (hn : 0 < subsignalLoad K t Q n) :
    Tendsto (fun P : ℝ => userSubsignalTinRate K t ch Q k n P / Real.log P) atTop
      (nhds ((subsignalLoad K t Q n / cumulLoad K t Q (bottleneckUser K t ch Q)) *
        ch.α (bottleneckUser K t ch Q))) := by
  set w := bottleneckUser K t ch Q
  have hgap := powerExponent_sub_prev_eq (t := t) ch Q n
  have hgap_pos : 0 < powerExponent K t ch Q n - prevPowerExponent K t ch Q n := by
    rw [hgap]
    exact mul_pos (div_pos hn (cumulLoad_pos htK hQ w)) (ch.α_pos w)
  have hlim := tendsto_tinRate_div_log (prevPowerExponent_nonneg K t ch Q n) (sub_pos.mp hgap_pos)
    (powerExponent_le_alpha K t ch Q n k hnk)
  rwa [hgap] at hlim

/-! ## Sub-Signal and Overall GNDT Delivery Time Achievability (Theorem 1) -/

/-- Exact sub-signal GNDT equality: every active sub-signal `n` achieves delivery time equal to
the target GNDT `T(K, γ, Q, α)`. -/
theorem subsignal_gndt_eq {K t : ℕ} (ch : ChannelParams K) {Q : QualityProfile K} [NeZero K]
    (htK : t < K) (hQ : IsPositiveQuality Q) {n : Fin K} (hn : 0 < subsignalLoad K t Q n) :
    (subsignalLoad K t Q n / (Nat.choose K t : ℝ)) /
        ((subsignalLoad K t Q n / cumulLoad K t Q (bottleneckUser K t ch Q)) *
          ch.α (bottleneckUser K t ch Q)) =
      deliveryTime K t ch Q := by
  have hℓ : subsignalLoad K t Q n ≠ 0 := ne_of_gt hn
  have hL : cumulLoad K t Q (bottleneckUser K t ch Q) ≠ 0 :=
    ne_of_gt (cumulLoad_pos htK hQ (bottleneckUser K t ch Q))
  have hα : ch.α (bottleneckUser K t ch Q) ≠ 0 := ne_of_gt (ch.α_pos (bottleneckUser K t ch Q))
  have hC : (Nat.choose K t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (le_of_lt htK)))
  rw [bottleneckUser_spec K t ch Q]
  field_simp

/-- Asymptotic normalization ratio `log(1 + P) / log P → 1` as `P → ∞`. -/
private theorem tendsto_log_one_add_div_log :
    Tendsto (fun P : ℝ => Real.log (1 + P) / Real.log P) atTop (nhds 1) := by
  have h_upper : Tendsto (fun P : ℝ => Real.log 2 / Real.log P + 1) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    rw [le_div_iff₀ (Real.log_pos hP), one_mul]
    exact Real.log_le_log (by linarith) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    have hlogP : 0 < Real.log P := Real.log_pos hP
    have hle : Real.log (1 + P) ≤ Real.log (2 * P) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlogP)
    rwa [add_div, div_self (ne_of_gt hlogP)] at hdiv

/-- Physical finite-SNR delivery delay `ℓ_n(Q) / (choose K t * r_{k,n}(P))` required by user `k`
to decode sub-signal `n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def subsignalDelay (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (k n : Fin K) (P : ℝ) : ℝ :=
  (subsignalLoad K t Q n / (Nat.choose K t : ℝ)) / userSubsignalTinRate K t ch Q k n P

theorem subsignalDelay_def (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K]
    (k n : Fin K) (P : ℝ) :
    subsignalDelay K t ch Q k n P =
      (subsignalLoad K t Q n / (Nat.choose K t : ℝ)) / userSubsignalTinRate K t ch Q k n P := rfl

/-- Each active sub-signal `n ≤ k` achieves the target GNDT `T(K, γ, Q, α)` at receiver `k`. -/
theorem gndtLimit_subsignalDelay {K t : ℕ} (ch : ChannelParams K) {Q : QualityProfile K}
    [NeZero K] (htK : t < K) (hQ : IsPositiveQuality Q) {k n : Fin K} (hnk : n ≤ k)
    (hn : 0 < subsignalLoad K t Q n) :
    gndtLimit (subsignalDelay K t ch Q k n) (deliveryTime K t ch Q) := by
  change Tendsto (fun P : ℝ => subsignalDelay K t ch Q k n P * Real.log (1 + P)) atTop
    (nhds (deliveryTime K t ch Q))
  set w := bottleneckUser K t ch Q
  set R := (subsignalLoad K t Q n / cumulLoad K t Q w) * ch.α w
  have hR_ne : R ≠ 0 :=
    ne_of_gt (mul_pos (div_pos hn (cumulLoad_pos htK hQ w)) (ch.α_pos w))
  have hrate := tendsto_userSubsignalTinRate_div_log ch htK hQ hnk hn
  have hquot :
      Tendsto (fun P : ℝ => (subsignalLoad K t Q n / (Nat.choose K t : ℝ)) /
          (userSubsignalTinRate K t ch Q k n P / Real.log P) *
          (Real.log (1 + P) / Real.log P)) atTop
        (nhds (((subsignalLoad K t Q n / (Nat.choose K t : ℝ)) / R) * 1)) :=
    (tendsto_const_nhds.div hrate hR_ne).mul tendsto_log_one_add_div_log
  rw [mul_one, subsignal_gndt_eq ch htK hQ hn] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  have hlog_ne : Real.log P ≠ 0 := ne_of_gt (Real.log_pos hP)
  rw [subsignalDelay_def]
  field_simp

/-- Active `(user, sub-signal)` decoding pairs `(k, n)` with `n ≤ k` and `ℓ_n(Q) > 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def activeSubsignalPairs (K t : ℕ)
    (Q : QualityProfile K) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p : Fin K × Fin K => p.2 ≤ p.1 ∧ 0 < subsignalLoad K t Q p.2

theorem activeSubsignalPairs_nonempty {K t : ℕ} [NeZero K] (htK : t < K)
    {Q : QualityProfile K} (hQ : IsPositiveQuality Q) :
    (activeSubsignalPairs K t Q).Nonempty := by
  have hK : 0 < K := NeZero.pos K
  refine ⟨(⟨0, hK⟩, ⟨0, hK⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
  rw [subsignalLoad_zero]
  exact mul_pos (hQ ⟨0, hK⟩) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- Overall system delivery delay across all users and their required active sub-signals. -/
@[expose, nolint defsWithUnderscore] noncomputable def overallDeliveryDelay (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] (htK : t < K)
    (hQ : IsPositiveQuality Q) (P : ℝ) : ℝ :=
  Finset.sup' (activeSubsignalPairs K t Q) (activeSubsignalPairs_nonempty htK hQ) fun p =>
    subsignalDelay K t ch Q p.1 p.2 P

/-- Finite-maximum preservation of `Filter.Tendsto` over a nonempty `Finset`. -/
private theorem tendsto_sup'_nhds {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (L : ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds L)) :
    Tendsto (fun P : ℝ => Finset.sup' s hs fun i => f i P) atTop (nhds L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ P in atTop, ∀ i ∈ s, dist (f i P) L < ε :=
    Filter.eventually_all_finset s |>.mpr fun i hi => Metric.tendsto_nhds.mp (hf i hi) ε hε
  filter_upwards [hall] with P hP
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hs
    linarith [Finset.le_sup' (fun i => f i P) hi₀, abs_lt.mp (Real.dist_eq (f i₀ P) L ▸ hP i₀ hi₀)]
  · have hsup : Finset.sup' s hs (fun i => f i P) < L + ε :=
      (Finset.sup'_lt_iff _).mpr fun i hi => by
        linarith [abs_lt.mp (Real.dist_eq (f i P) L ▸ hP i hi)]
    linarith

/-- **Theorem 1 (`theGeneralCase`)**: For a `K`-user degraded broadcast channel with cache
replication `0 ≤ t < K`, channel strengths `α`, and positive scalable quality profile `Q`,
superposition coding with bottleneck-normalized power allocation satisfies the transmit power
constraint for all `P ≥ 1`, achieves the target GNDT `T(K, γ, Q, α)` on every active sub-signal
`n ≤ k` at every receiver `k`, and achieves overall system GNDT equal to `T(K, γ, Q, α)`. -/
theorem theorem_general_case {K t : ℕ} (ch : ChannelParams K) {Q : QualityProfile K} [NeZero K]
    (htK : t < K) (hQ : IsPositiveQuality Q) :
    (∀ {P : ℝ}, 1 ≤ P →
        (∀ n : Fin K, 0 ≤ subsignalPower K t ch Q n P) ∧
          (∑ n : Fin K, subsignalPower K t ch Q n P) ≤ 1) ∧
      (∀ k n : Fin K, n ≤ k → 0 < subsignalLoad K t Q n →
        gndtLimit (subsignalDelay K t ch Q k n) (deliveryTime K t ch Q)) ∧
      gndtLimit (overallDeliveryDelay K t ch Q htK hQ) (deliveryTime K t ch Q) := by
  refine ⟨fun hP => ⟨fun n => subsignalPower_nonneg K t ch Q n hP,
      sum_subsignalPower_le_one K t ch Q hP⟩,
    fun k n hnk hn => gndtLimit_subsignalDelay ch htK hQ hnk hn, ?_⟩
  change Tendsto (fun P : ℝ => overallDeliveryDelay K t ch Q htK hQ P * Real.log (1 + P)) atTop
    (nhds (deliveryTime K t ch Q))
  have hcongr :
      (fun P : ℝ => overallDeliveryDelay K t ch Q htK hQ P * Real.log (1 + P)) =ᶠ[atTop]
        (fun P : ℝ => Finset.sup' (activeSubsignalPairs K t Q)
          (activeSubsignalPairs_nonempty htK hQ) fun p =>
            subsignalDelay K t ch Q p.1 p.2 P * Real.log (1 + P)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
    have hlog : 0 < Real.log (1 + P) := Real.log_pos (by linarith)
    unfold overallDeliveryDelay
    apply le_antisymm
    · rw [← le_div_iff₀ hlog, Finset.sup'_le_iff]
      intro p hp
      rw [le_div_iff₀ hlog]
      exact Finset.le_sup' (fun q => subsignalDelay K t ch Q q.1 q.2 P * Real.log (1 + P)) hp
    · rw [Finset.sup'_le_iff]
      intro p hp
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun q => subsignalDelay K t ch Q q.1 q.2 P) hp) (le_of_lt hlog)
  refine (tendsto_sup'_nhds (activeSubsignalPairs K t Q) (activeSubsignalPairs_nonempty htK hQ)
    (fun p P => subsignalDelay K t ch Q p.1 p.2 P * Real.log (1 + P))
    (deliveryTime K t ch Q) ?_).congr' hcongr.symm
  intro p hp
  rw [activeSubsignalPairs, Finset.mem_filter] at hp
  exact gndtLimit_subsignalDelay ch htK hQ hp.2.1 hp.2.2

end Papers.arxiv_2403_01558

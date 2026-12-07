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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

public section

namespace Papers.arxiv_2403_01558

open Finset

/-!
# Core Definitions and Combinatorial Identities

This module defines the system model, channel strength parameters, scalable quality profiles,
sub-signal and cumulative information loads, achievable Generalized Normalized Delivery Time (GNDT),
and Maddah-Ali–Niesen baseline delay from:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1` (Sections I–IV).

Indices `k : Fin K` represent users `1, ..., K` in 0-based indexing (`k.1 + 1` in 1-based paper
notation), and `t : ℕ` denotes the integer cache-replication factor `K * γ` with `t < K`.
-/

/-- Pascal's identity in the form used in Section I-F (Equation (3)). -/
private theorem pascal_choose (r n : ℕ) :
    Nat.choose (r + 1) (n + 1) = Nat.choose r n + Nat.choose r (n + 1) :=
  Nat.choose_succ_succ r n

/-- Hockey-stick identity over `Finset.range` (Section I-F, Equation (2) with `r = 0`). -/
theorem hockeyStick_range (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose k m = Nat.choose (n + 1) (m + 1) := by
  induction n with
  | zero =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_one, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) m]
    ring

/-- Hockey-stick identity over `Finset.Ico r (n + 1)` for `r ≤ n + 1` (Section I-F,
Equation (2)). -/
theorem hockeyStick_Ico {r n : ℕ} (h : r ≤ n + 1) (m : ℕ) :
    ∑ k ∈ Finset.Ico r (n + 1), Nat.choose k m =
      Nat.choose (n + 1) (m + 1) - Nat.choose r (m + 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => Nat.choose k m) h
  rw [hockeyStick_range] at hsplit
  cases r with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.zero_add] at hsplit
    rw [Nat.choose_zero_succ, Nat.sub_zero]
    exact hsplit
  | succ r' =>
    rw [hockeyStick_range r' m] at hsplit
    omega

/-- Shifted Hockey-stick sum appearing in cumulative information loads `L_w(Q)`:
`∑ j ∈ range w, choose (K - w + j) t = choose K (t + 1) - choose (K - w) (t + 1)`
for `w ≤ K`. -/
theorem hockeyStick_shifted {K w : ℕ} (hw : w ≤ K) (t : ℕ) :
    ∑ j ∈ Finset.range w, Nat.choose (K - w + j) t =
      Nat.choose K (t + 1) - Nat.choose (K - w) (t + 1) := by
  cases w with
  | zero => simp
  | succ w' =>
    have hreidx : ∑ j ∈ Finset.range (w' + 1), Nat.choose (K - (w' + 1) + j) t =
        ∑ k ∈ Finset.Ico (K - (w' + 1)) K, Nat.choose k t := by
      refine Finset.sum_bij (fun j _ => K - (w' + 1) + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Ico]
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨k - (K - (w' + 1)), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hreidx]
    cases K with
    | zero => omega
    | succ K' =>
      have hle : K' + 1 - (w' + 1) ≤ K' + 1 := by omega
      exact hockeyStick_Ico hle t

/-- Strictly positive binomial difference `choose K (t + 1) - choose (K - w) (t + 1) > 0`
whenever `1 ≤ w ≤ K` and `t < K`. -/
theorem choose_sub_choose_pos {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w ≤ K) (ht : t < K) :
    0 < Nat.choose K (t + 1) - Nat.choose (K - w) (t + 1) := by
  have hpos : 0 < Nat.choose K (t + 1) := Nat.choose_pos (by omega)
  by_cases hlt : K - w < t + 1
  · rw [Nat.choose_eq_zero_of_lt hlt]
    omega
  · push Not at hlt
    have hmono : Nat.choose (K - w) (t + 1) ≤ Nat.choose (K - 1) (t + 1) :=
      Nat.choose_le_choose (t + 1) (by omega)
    obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    simp only [Nat.succ_sub_one] at hmono ⊢
    rw [Nat.choose_succ_succ K' t] at hpos ⊢
    have hp : 0 < Nat.choose K' t := Nat.choose_pos (by omega)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Real-cast version of `choose_sub_choose_pos`. -/
theorem choose_sub_choose_cast_pos {K t w : ℕ} (hw1 : 1 ≤ w) (hwK : w ≤ K) (ht : t < K) :
    (0 : ℝ) < (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ) := by
  have h := choose_sub_choose_pos hw1 hwK ht
  have hle : Nat.choose (K - w) (t + 1) ≤ Nat.choose K (t + 1) :=
    Nat.choose_le_choose (t + 1) (by omega)
  have hcast : ((Nat.choose K (t + 1) - Nat.choose (K - w) (t + 1) : ℕ) : ℝ) =
      (Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ) :=
    Nat.cast_sub hle
  rw [← hcast]
  exact Nat.cast_pos.mpr h

/-- Maddah-Ali–Niesen normalized delivery time `T_MAN = K(1 - γ) / (1 + Kγ)` parameterized by
`K` users and integer cache replication `t = Kγ` (Section I, Equation (1)). -/
@[expose, nolint defsWithUnderscore] noncomputable def tMAN (K t : ℕ) : ℝ :=
  ((K : ℝ) - (t : ℝ)) / ((t : ℝ) + 1)

theorem tMAN_def (K t : ℕ) :
    tMAN K t = ((K : ℝ) - (t : ℝ)) / ((t : ℝ) + 1) := rfl

theorem tMAN_pos {K t : ℕ} (ht : t < K) : 0 < tMAN K t := by
  rw [tMAN_def]
  have h1 : (0 : ℝ) < (K : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (K : ℝ) := Nat.cast_lt.mpr ht
    linarith
  have h2 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  exact div_pos h1 h2

/-- Fundamental binomial identity `T_MAN * choose K t = choose K (t + 1)` for `t < K`
(used in Equation (30) and Appendix B). -/
theorem tMAN_mul_choose {K t : ℕ} (ht : t < K) :
    tMAN K t * (Nat.choose K t : ℝ) = (Nat.choose K (t + 1) : ℝ) := by
  rw [tMAN_def]
  have hnat : Nat.choose K (t + 1) * (t + 1) = Nat.choose K t * (K - t) := by
    have h2 := Nat.choose_succ_right_eq K t
    linarith
  have hreal : (Nat.choose K (t + 1) : ℝ) * ((t : ℝ) + 1) =
      (Nat.choose K t : ℝ) * ((K : ℝ) - (t : ℝ)) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast [Nat.cast_sub (le_of_lt ht)] at hcast
    exact hcast
  have hden : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hden]
  linarith

/-- Normalized channel strength parameters `α_1 ≤ α_2 ≤ ... ≤ α_K` in `(0, 1]`
(Section II, Equation (7) and Section III). -/
structure ChannelParams (K : ℕ) where
  /-- Per-user normalized channel strength `α_k ∈ (0, 1]`. -/
  α : Fin K → ℝ
  /-- Strict positivity `0 < α_k`. -/
  α_pos : ∀ k, 0 < α k
  /-- Normalization bound `α_k ≤ 1`. -/
  α_le_one : ∀ k, α k ≤ 1
  /-- Ascending order `α_k ≤ α_{k+1}`. -/
  α_mono : Monotone α

attribute [nolint defsWithUnderscore] ChannelParams.α

@[ext]
theorem ChannelParams.ext {K : ℕ} {c₁ c₂ : ChannelParams K} (h : c₁.α = c₂.α) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [ChannelParams.mk.injEq]
  exact h

/-- Scalable file quality allocation `0 ≤ Q_1 ≤ Q_2 ≤ ... ≤ Q_K ≤ 1` across `K` users
(Section II and Section III). -/
structure QualityProfile (K : ℕ) where
  /-- Per-user delivered quality `Q_k ∈ [0, 1]`. -/
  Q : Fin K → ℝ
  /-- Non-negativity `0 ≤ Q_k`. -/
  Q_nonneg : ∀ k, 0 ≤ Q k
  /-- Maximum quality normalization `Q_k ≤ 1`. -/
  Q_le_one : ∀ k, Q k ≤ 1
  /-- Ascending quality hierarchy `Q_k ≤ Q_{k+1}`. -/
  Q_mono : Monotone Q

attribute [nolint defsWithUnderscore] QualityProfile.Q

@[ext]
theorem QualityProfile.ext {K : ℕ} {q₁ q₂ : QualityProfile K} (h : q₁.Q = q₂.Q) : q₁ = q₂ := by
  cases q₁
  cases q₂
  simp only [QualityProfile.mk.injEq]
  exact h

/-- Predicate asserting strictly positive delivered quality `Q_k ∈ (0, 1]` for all users
(Section III). -/
@[expose, nolint defsWithUnderscore] def IsPositiveQuality {K : ℕ} (Q : QualityProfile K) : Prop :=
  ∀ k : Fin K, 0 < Q.Q k

/-- Helper reading `Q_j` at natural index `j` (totalized to `0` for `j ≥ K`). -/
@[expose, nolint defsWithUnderscore] def qualityAt {K : ℕ} (Q : QualityProfile K) (j : ℕ) : ℝ :=
  if hj : j < K then Q.Q ⟨j, hj⟩ else 0

@[simp]
theorem qualityAt_of_lt {K : ℕ} (Q : QualityProfile K) {j : ℕ} (hj : j < K) :
    qualityAt Q j = Q.Q ⟨j, hj⟩ :=
  show (if h : j < K then Q.Q ⟨j, h⟩ else 0) = Q.Q ⟨j, hj⟩ from dite_eq_left hj

/-- Quality layer increment `q_n = Q_n - Q_{n-1}` with `Q_0 = 0` (Section II, lines 295–298). -/
@[expose, nolint defsWithUnderscore] def qualityLayer {K : ℕ} (Q : QualityProfile K)
    (n : Fin K) : ℝ :=
  if h : 0 < n.1 then Q.Q n - Q.Q ⟨n.1 - 1, by omega⟩ else Q.Q n

@[simp]
theorem qualityLayer_zero {K : ℕ} (Q : QualityProfile K) (hK : 0 < K) :
    qualityLayer Q ⟨0, hK⟩ = Q.Q ⟨0, hK⟩ := rfl

theorem qualityLayer_succ {K : ℕ} (Q : QualityProfile K) (i : ℕ) (hi : i + 1 < K) :
    qualityLayer Q ⟨i + 1, hi⟩ = Q.Q ⟨i + 1, hi⟩ - Q.Q ⟨i, by omega⟩ := rfl

theorem qualityLayer_nonneg {K : ℕ} (Q : QualityProfile K) (n : Fin K) :
    0 ≤ qualityLayer Q n := by
  unfold qualityLayer
  split_ifs with h
  · have hle : (⟨n.1 - 1, by omega⟩ : Fin K) ≤ n := Fin.mk_le_mk.mpr (by omega)
    linarith [Q.Q_mono hle]
  · exact Q.Q_nonneg n

/-- Summing quality layers `q_1 + ... + q_k` recovers `Q_k` (Section II, line 297). -/
theorem sum_qualityLayer_eq {K : ℕ} (Q : QualityProfile K) (k : ℕ) (hk : k < K) :
    ∑ j ∈ Finset.range (k + 1), (if hj : j < K then qualityLayer Q ⟨j, hj⟩ else 0) =
      Q.Q ⟨k, hk⟩ := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, dite_eq_left hk, qualityLayer_zero Q hk]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hk, qualityLayer_succ Q k hk]
    ring

/-- Normalized information load `ℓ_n(Q)` transmitted in sub-signal `x_n` (Section IV-A,
Equation (17), and Appendix C, Equation (28)). Here `n : Fin K` corresponds to 1-based user
`n.1 + 1`. -/
@[expose, nolint defsWithUnderscore] def subsignalLoad (K t : ℕ) (Q : QualityProfile K)
    (n : Fin K) : ℝ :=
  qualityLayer Q n * (Nat.choose (K - 1) t : ℝ) +
    if h : 0 < n.1 then
      Q.Q ⟨n.1 - 1, by omega⟩ * (Nat.choose (K - (n.1 + 1)) t : ℝ) +
        if 1 ≤ t then
          ∑ i ∈ Finset.Ico 1 n.1,
            (Q.Q ⟨n.1 - 1, by omega⟩ - qualityAt Q (i - 1)) *
              (Nat.choose (K - (n.1 + 1) + i - 1) (t - 1) : ℝ)
        else 0
    else 0

theorem subsignalLoad_def (K t : ℕ) (Q : QualityProfile K) (n : Fin K) :
    subsignalLoad K t Q n =
      qualityLayer Q n * (Nat.choose (K - 1) t : ℝ) +
        if h : 0 < n.1 then
          Q.Q ⟨n.1 - 1, by omega⟩ * (Nat.choose (K - (n.1 + 1)) t : ℝ) +
            if 1 ≤ t then
              ∑ i ∈ Finset.Ico 1 n.1,
                (Q.Q ⟨n.1 - 1, by omega⟩ - qualityAt Q (i - 1)) *
                  (Nat.choose (K - (n.1 + 1) + i - 1) (t - 1) : ℝ)
            else 0
        else 0 := rfl

@[simp]
theorem subsignalLoad_zero (K t : ℕ) (Q : QualityProfile K) (hK : 0 < K) :
    subsignalLoad K t Q ⟨0, hK⟩ = Q.Q ⟨0, hK⟩ * (Nat.choose (K - 1) t : ℝ) := by
  rw [subsignalLoad_def, dite_eq_right (Nat.not_lt_zero 0), add_zero, qualityLayer_zero Q hK]

@[simp]
theorem subsignalLoad_t_zero (K : ℕ) (Q : QualityProfile K) (n : Fin K) :
    subsignalLoad K 0 Q n = Q.Q n := by
  rw [subsignalLoad_def]
  split_ifs with h ht
  · omega
  · rw [qualityLayer, dite_eq_left h]
    change (Q.Q n - Q.Q ⟨n.1 - 1, by omega⟩) * (Nat.choose (K - 1) 0 : ℝ) +
        (Q.Q ⟨n.1 - 1, by omega⟩ * (Nat.choose (K - (n.1 + 1)) 0 : ℝ) + 0) = Q.Q n
    simp
  · rw [qualityLayer, dite_eq_right h]
    simp

theorem subsignalLoad_nonneg (K t : ℕ) (Q : QualityProfile K) (n : Fin K) :
    0 ≤ subsignalLoad K t Q n := by
  rw [subsignalLoad_def]
  have h1 : 0 ≤ qualityLayer Q n * (Nat.choose (K - 1) t : ℝ) :=
    mul_nonneg (qualityLayer_nonneg Q n) (Nat.cast_nonneg _)
  split_ifs with h ht
  · have h2 : 0 ≤ Q.Q ⟨n.1 - 1, by omega⟩ * (Nat.choose (K - (n.1 + 1)) t : ℝ) :=
      mul_nonneg (Q.Q_nonneg _) (Nat.cast_nonneg _)
    have h3 : 0 ≤ ∑ i ∈ Finset.Ico 1 n.1,
        (Q.Q ⟨n.1 - 1, by omega⟩ - qualityAt Q (i - 1)) *
          (Nat.choose (K - (n.1 + 1) + i - 1) (t - 1) : ℝ) := by
      refine Finset.sum_nonneg fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [qualityAt_of_lt Q (by omega)]
      have hle : (⟨i - 1, by omega⟩ : Fin K) ≤ ⟨n.1 - 1, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      exact mul_nonneg (sub_nonneg.mpr (Q.Q_mono hle)) (Nat.cast_nonneg _)
    linarith
  · have h2 : 0 ≤ Q.Q ⟨n.1 - 1, by omega⟩ * (Nat.choose (K - (n.1 + 1)) t : ℝ) :=
      mul_nonneg (Q.Q_nonneg _) (Nat.cast_nonneg _)
    linarith
  · linarith

/-- Cumulative normalized information load `L_w(Q) = ∑_{j=1}^w Q_j * choose (K - w + j - 1) t`
for users `[w]` (Section III, Equation (10) numerator, and Section IV-A, Equation (19)).
Here `w : Fin K` represents 1-based prefix `[w.1 + 1]`. -/
@[expose, nolint defsWithUnderscore] def cumulLoad (K t : ℕ) (Q : QualityProfile K)
    (w : Fin K) : ℝ :=
  ∑ j ∈ Finset.range (w.1 + 1),
    qualityAt Q j * (Nat.choose (K - (w.1 + 1) + j) t : ℝ)

theorem cumulLoad_def (K t : ℕ) (Q : QualityProfile K) (w : Fin K) :
    cumulLoad K t Q w =
      ∑ j ∈ Finset.range (w.1 + 1),
        qualityAt Q j * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) := rfl

@[simp]
theorem cumulLoad_zero (K t : ℕ) (Q : QualityProfile K) (hK : 0 < K) :
    cumulLoad K t Q ⟨0, hK⟩ = Q.Q ⟨0, hK⟩ * (Nat.choose (K - 1) t : ℝ) := by
  rw [cumulLoad_def, Finset.sum_range_one, qualityAt_of_lt Q hK]
  simp

theorem cumulLoad_nonneg (K t : ℕ) (Q : QualityProfile K) (w : Fin K) :
    0 ≤ cumulLoad K t Q w := by
  rw [cumulLoad_def]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [qualityAt_of_lt Q (by omega)]
  exact mul_nonneg (Q.Q_nonneg _) (Nat.cast_nonneg _)

/-- Positivity of `cumulLoad K t Q w` when `t < K` and `Q` is strictly positive. -/
theorem cumulLoad_pos {K t : ℕ} (ht : t < K) {Q : QualityProfile K} (hQ : IsPositiveQuality Q)
    (w : Fin K) : 0 < cumulLoad K t Q w := by
  rw [cumulLoad_def]
  refine Finset.sum_pos' (fun j hj => ?_) ?_
  · rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt Q (by omega)]
    exact mul_nonneg (Q.Q_nonneg _) (Nat.cast_nonneg _)
  · refine ⟨w.1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [qualityAt_of_lt Q w.2]
    have hidx : K - (w.1 + 1) + w.1 = K - 1 := by omega
    rw [hidx]
    exact mul_pos (hQ ⟨w.1, w.2⟩) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- Achievable delivery time `T(K, γ, Q, α)` from Theorem 1 (Equation (10)). -/
@[expose, nolint defsWithUnderscore] noncomputable def deliveryTime (K t : ℕ)
    (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun w : Fin K =>
    cumulLoad K t Q w / (ch.α w * (Nat.choose K t : ℝ))

theorem deliveryTime_def (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K) [NeZero K] :
    deliveryTime K t ch Q =
      Finset.sup' Finset.univ Finset.univ_nonempty fun w : Fin K =>
        cumulLoad K t Q w / (ch.α w * (Nat.choose K t : ℝ)) := rfl

theorem deliveryTime_le_iff {K t : ℕ} {ch : ChannelParams K} {Q : QualityProfile K}
    [NeZero K] {B : ℝ} :
    deliveryTime K t ch Q ≤ B ↔
      ∀ w : Fin K, cumulLoad K t Q w / (ch.α w * (Nat.choose K t : ℝ)) ≤ B := by
  rw [deliveryTime_def, Finset.sup'_le_iff]
  simp

theorem term_le_deliveryTime (K t : ℕ) (ch : ChannelParams K) (Q : QualityProfile K)
    [NeZero K] (w : Fin K) :
    cumulLoad K t Q w / (ch.α w * (Nat.choose K t : ℝ)) ≤ deliveryTime K t ch Q :=
  Finset.le_sup' (fun u : Fin K => cumulLoad K t Q u / (ch.α u * (Nat.choose K t : ℝ)))
    (Finset.mem_univ w)

/-- Closed-form two-type delivery time formula from Theorem 2 (Equation (11)). -/
@[expose, nolint defsWithUnderscore] noncomputable def twoTypeDeliveryTime (K t w : ℕ)
    (α Q : ℝ) : ℝ :=
  max ((Q / α) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
    (Nat.choose K t : ℝ))) (tMAN K t)

theorem twoTypeDeliveryTime_def (K t w : ℕ) (α Q : ℝ) :
    twoTypeDeliveryTime K t w α Q =
      max ((Q / α) * (((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ)) /
        (Nat.choose K t : ℝ))) (tMAN K t) := rfl

/-- Optimal degraded-user quality `Q*` achieving `T_MAN` in the two-type channel from Corollary 1
(Equation (12)). -/
@[expose, nolint defsWithUnderscore] noncomputable def twoTypeOptQuality (K t w : ℕ)
    (α : ℝ) : ℝ :=
  min ((α * (Nat.choose K (t + 1) : ℝ)) /
    ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ))) 1

theorem twoTypeOptQuality_def (K t w : ℕ) (α : ℝ) :
    twoTypeOptQuality K t w α =
      min ((α * (Nat.choose K (t + 1) : ℝ)) /
        ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - w) (t + 1) : ℝ))) 1 := rfl

/-- Generalized Degrees of Freedom (GDoF) channel strength `α_k = log(max {1, |h_k|^2}) / log P`
from Section II (Equation (7)). -/
@[expose, nolint defsWithUnderscore] noncomputable def gdofChannelStrength (h : ℂ)
    (P : ℝ) : ℝ :=
  Real.log (max 1 (Complex.normSq h)) / Real.log P

theorem gdofChannelStrength_def (h : ℂ) (P : ℝ) :
    gdofChannelStrength h P = Real.log (max 1 (Complex.normSq h)) / Real.log P := rfl

/-- Generalized Normalized Delivery Time (GNDT) `T = lim_{P → ∞} T(P, Q) * log(1 + P)` from
Section II-A (Equation (9)). -/
@[expose, nolint defsWithUnderscore] noncomputable def gndtLimit (delay : ℝ → ℝ)
    (T : ℝ) : Prop :=
  Filter.Tendsto (fun P : ℝ => delay P * Real.log (1 + P)) Filter.atTop (nhds T)

end Papers.arxiv_2403_01558

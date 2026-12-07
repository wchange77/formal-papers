module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.EarlyPhaseCLT
public import Papers.arxiv_2605_19131.FluctuationProfile
public import Papers.arxiv_2605_19131.MiddlePhases

import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Macroscopic Bias Transition at Rounds `T_2` and `T_3`

This module formalizes the macroscopic bias transition rounds `T_2` and `T_3 = T_2 + b` and the
logarithmic closeness of `1 - U` and `1 - L` (`\label{lem: T_2}`,
and `\label{lem: l and u close}`) from Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.t1Round`, `leadBias`, `leadLogFract`, `t2Step`, `t2RoundInt`, and
  `exists_t2_iterate_bounds`: macroscopic bias transition time `T_2` and iterate sandwich.
* `Papers.arxiv_2605_19131.lowerFracVal`, `upperFracVal`, `lowerFracL`, `upperFracU`,
  `middlePhasePathEvent_t3_sandwich`, and `exists_t3_sandwich_holdsWithProbOneSubOStar`: round-`T_3`
  linear-bias sandwich `L n ≤ M_{T_3} ≤ U n` with probability `1 - o⋆(1)`.
* `Papers.arxiv_2605_19131.exists_lowerFracVal_upperFracVal_close_uniform` and
  `l_and_u_close_holdsWithProbOneSubOStar`: logarithmic closeness of `1 - U` and `1 - L` and
  convergence `L, U → 1`.

## Source correspondence

* Section 1.2 (`\label{lem: T_2}`, `main.tex:435–509`) and
  Section 2.1 (`\label{lem: l and u close}`, `main.tex:580–615`).
* Section 2 (`\label{subsec: Proof of T_2}`, `main.tex:892–985, 1536–1579`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

private lemma tendsto_gamma_neg {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun a : ℕ ↦ γ ^ (-(a : ℝ))) atTop (𝓝 0) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hγ_pos.le)
    (inv_lt_one_of_one_lt₀ hγ)
  refine h.congr fun a ↦ ?_
  rw [inv_pow, Real.rpow_neg hγ_pos.le, Real.rpow_natCast]

/-! ### Transition Times `t_1`, `T_2`, `T_3` and Fractional Bias Coordinates -/

/-- Early-phase cutoff round `t_1 = ⌊log_γ C⌋₊` (`\label{eq:t1}`, line 391). -/
noncomputable def t1Round (γ C : ℝ) : ℕ :=
  ⌊Real.logb γ C⌋₊

/-- Definitional unfolding of `t1Round`. -/
theorem t1Round_def (γ C : ℝ) : t1Round γ C = ⌊Real.logb γ C⌋₊ := by rfl

@[simp]
theorem t1Round_apply (γ C : ℝ) : t1Round γ C = ⌊Real.logb γ C⌋₊ := by rfl

/-- Majority bias `\tilde X_{t_1} = M_{t_1} - n / 2 = |X_{t_1} - n / 2|` at round `t₁`
(Section 1.2, line 408). -/
noncomputable def leadBias {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  majorityCount n X t₁ ω - (n : ℝ) / 2

/-- Definitional unfolding of `leadBias`. -/
theorem leadBias_def {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    leadBias n t₁ X ω = majorityCount n X t₁ ω - (n : ℝ) / 2 := by rfl

@[simp]
theorem leadBias_apply {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    leadBias n t₁ X ω = majorityCount n X t₁ ω - (n : ℝ) / 2 := by rfl

/-- Logarithmic fractional part `\Phi = {\log_γ (n / \tilde X_{t_1})} ∈ [0, 1)`
(`\label{eq:t2}`, line 443). -/
noncomputable def leadLogFract {Ω : Type*} (γ : ℝ) (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  Int.fract (Real.logb γ ((n : ℝ) / leadBias n t₁ X ω))

/-- Definitional unfolding of `leadLogFract`. -/
theorem leadLogFract_def {Ω : Type*} (γ : ℝ) (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    leadLogFract γ n t₁ X ω = Int.fract (Real.logb γ ((n : ℝ) / leadBias n t₁ X ω)) := by rfl

/-- Every `leadLogFract` value lies in `[0, 1)`. -/
theorem leadLogFract_mem_Ico {Ω : Type*} (γ : ℝ) (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    leadLogFract γ n t₁ X ω ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Integer transition time `T_2 = t_1 + ⌊log_γ (n / \tilde X_{t_1})⌋ - a ∈ ℤ` without saturating
natural subtraction (`\label{eq:t2}`, line 439). -/
noncomputable def t2RoundInt {Ω : Type*} (γ : ℝ) (a n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℤ :=
  (t₁ : ℤ) + ⌊Real.logb γ ((n : ℝ) / leadBias n t₁ X ω)⌋ - (a : ℤ)

/-- Definitional unfolding of `t2RoundInt`. -/
theorem t2RoundInt_def {Ω : Type*} (γ : ℝ) (a n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    t2RoundInt γ a n t₁ X ω =
      (t₁ : ℤ) + ⌊Real.logb γ ((n : ℝ) / leadBias n t₁ X ω)⌋ - (a : ℤ) := by rfl

/-- Natural-number step count `T_2 - t_1 = ⌊log_γ (n / \tilde X_{t_1})⌋₊ - a` from `t₁` to `T_2`. -/
noncomputable def t2Step {Ω : Type*} (γ : ℝ) (a n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  ⌊Real.logb γ ((n : ℝ) / leadBias n t₁ X ω)⌋₊ - a

/-- Definitional unfolding of `t2Step`. -/
theorem t2Step_def {Ω : Type*} (γ : ℝ) (a n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    t2Step γ a n t₁ X ω = ⌊Real.logb γ ((n : ℝ) / leadBias n t₁ X ω)⌋₊ - a := by rfl

/-- Natural-number step count `T_3 - t_1 = (T_2 - t_1) + b` from `t₁` to `T_3` (line 494). -/
noncomputable def t3Step {Ω : Type*} (γ : ℝ) (a b n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  t2Step γ a n t₁ X ω + b

/-- Definitional unfolding of `t3Step`. -/
theorem t3Step_def {Ω : Type*} (γ : ℝ) (a b n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    t3Step γ a b n t₁ X ω = t2Step γ a n t₁ X ω + b := by rfl

/-- Deterministic lower fraction `L` as a function of `φ ∈ [0, 1]` (`\label{eq:lu}`, line 501). -/
noncomputable def lowerFracVal (f : ℝ → ℝ) (c γ : ℝ) (a b : ℕ) (C φ : ℝ) : ℝ :=
  f^[b] (1 / 2 + γ ^ (-(a : ℝ) - φ) * (1 - c * γ ^ (-(a : ℝ)))) * (1 - C ^ (-(1 / 4 : ℝ)))

/-- Definitional unfolding of `lowerFracVal`. -/
theorem lowerFracVal_def (f : ℝ → ℝ) (c γ : ℝ) (a b : ℕ) (C φ : ℝ) :
    lowerFracVal f c γ a b C φ =
      f^[b] (1 / 2 + γ ^ (-(a : ℝ) - φ) * (1 - c * γ ^ (-(a : ℝ)))) *
        (1 - C ^ (-(1 / 4 : ℝ))) := by rfl

/-- Deterministic upper fraction `U` as a function of `φ ∈ [0, 1]` (`\label{eq:lu}`, line 503). -/
noncomputable def upperFracVal (f : ℝ → ℝ) (γ : ℝ) (a b : ℕ) (C φ : ℝ) : ℝ :=
  f^[b] (1 / 2 + γ ^ (-(a : ℝ) - φ)) * (1 + C ^ (-(1 / 4 : ℝ)))

/-- Definitional unfolding of `upperFracVal`. -/
theorem upperFracVal_def (f : ℝ → ℝ) (γ : ℝ) (a b : ℕ) (C φ : ℝ) :
    upperFracVal f γ a b C φ =
      f^[b] (1 / 2 + γ ^ (-(a : ℝ) - φ)) * (1 + C ^ (-(1 / 4 : ℝ))) := by rfl

/-- Random lower fraction `L(a, b, C, n)` evaluated at `Φ = leadLogFract`. -/
noncomputable def lowerFracL {Ω : Type*} (f : ℝ → ℝ) (c γ : ℝ) (a b : ℕ) (C : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  lowerFracVal f c γ a b C (leadLogFract γ n (t1Round γ C) X ω)

/-- Definitional unfolding of `lowerFracL`. -/
theorem lowerFracL_def {Ω : Type*} (f : ℝ → ℝ) (c γ : ℝ) (a b : ℕ) (C : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    lowerFracL f c γ a b C n X ω =
      lowerFracVal f c γ a b C (leadLogFract γ n (t1Round γ C) X ω) := by rfl

/-- Random upper fraction `U(a, b, C, n)` evaluated at `Φ = leadLogFract`. -/
noncomputable def upperFracU {Ω : Type*} (f : ℝ → ℝ) (γ : ℝ) (a b : ℕ) (C : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  upperFracVal f γ a b C (leadLogFract γ n (t1Round γ C) X ω)

/-- Definitional unfolding of `upperFracU`. -/
theorem upperFracU_def {Ω : Type*} (f : ℝ → ℝ) (γ : ℝ) (a b : ℕ) (C : ℝ) (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    upperFracU f γ a b C n X ω =
      upperFracVal f γ a b C (leadLogFract γ n (t1Round γ C) X ω) := by rfl

/-! ### Lemma 1.10: Macroscopic Bias Transition at `T_2` -/

/-- Deterministic core of **Lemma 1.10**: whenever `0 < b₀ ≤ n^{3/4}` with
`(n : ℝ)^{1/4} ≥ max 2 (γ^{a + 1})` and `γ^{-a} ≤ (2 c_q + 2)⁻¹`, the step count
`s = ⌊log_γ (n / b₀)⌋₊ - a` satisfies `1 ≤ s`, `⌊log_γ (n / b₀)⌋ - a = (s : ℤ)`,
`γ^s * (b₀ / n) = γ^{-a - Int.fract (log_γ (n / b₀))}`, and the two-sided iterate sandwich
`1/2 + γ^{-a - Φ} (1 - c_q γ^{-a}) ≤ f^[s](1/2 + b₀ / n) ≤ 1/2 + γ^{-a - Φ}`. -/
theorem deterministic_t2_iterate_bounds {f : ℝ → ℝ} {m : ℕ} {β γ c_q : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hc_pos : 0 < c_q)
    (hquad : ∀ (t : ℕ), ∀ x ∈ Icc (0 : ℝ) (1 / 2), γ ^ t * x ≤ (2 * c_q + 2)⁻¹ →
      1 / 2 + γ ^ t * x * (1 - c_q * γ ^ t * x) ≤ f^[t] (1 / 2 + x))
    {a n : ℕ} (hn : 1 ≤ n) (ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹)
    (hn_large : max 2 (γ ^ (a + 1)) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    {b₀ : ℝ} (hb₀_pos : 0 < b₀) (hb₀_hi : b₀ ≤ (n : ℝ) ^ (3 / 4 : ℝ)) :
    let L_log := Real.logb γ ((n : ℝ) / b₀)
    let s := ⌊L_log⌋₊ - a
    let Φ := Int.fract L_log
    1 ≤ s ∧ ⌊L_log⌋ - (a : ℤ) = (s : ℤ) ∧ γ ^ s * (b₀ / (n : ℝ)) = γ ^ (-(a : ℝ) - Φ) ∧
      1 / 2 + γ ^ (-(a : ℝ) - Φ) * (1 - c_q * γ ^ (-(a : ℝ))) ≤
        f^[s] (1 / 2 + b₀ / (n : ℝ)) ∧
      f^[s] (1 / 2 + b₀ / (n : ℝ)) ≤ 1 / 2 + γ ^ (-(a : ℝ) - Φ) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_split : (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos]; norm_num
  have hdiv_ge_q : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / b₀ := by
    rw [le_div_iff₀ hb₀_pos]
    conv_rhs => rw [hn_split]
    exact mul_le_mul_of_nonneg_left hb₀_hi (Real.rpow_nonneg hnpos.le _)
  have hdiv_ge_pow : γ ^ (a + 1) ≤ (n : ℝ) / b₀ :=
    (le_max_right 2 _).trans (hn_large.trans hdiv_ge_q)
  have hdiv_ge_two : (2 : ℝ) ≤ (n : ℝ) / b₀ :=
    (le_max_left 2 _).trans (hn_large.trans hdiv_ge_q)
  have hx_mem : b₀ / (n : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg hb₀_pos.le hnpos.le, ?_⟩
    rw [div_le_iff₀ hnpos]
    have h1 := (le_div_iff₀ hb₀_pos).mp hdiv_ge_two
    linarith
  set L_log : ℝ := Real.logb γ ((n : ℝ) / b₀)
  have hL_ge : ((a + 1 : ℕ) : ℝ) ≤ L_log := by
    rw [← Real.logb_rpow (x := ((a + 1 : ℕ) : ℝ)) hγ_pos hγ1.ne', Real.rpow_natCast]
    exact Real.logb_le_logb_of_le hγ1 (pow_pos hγ_pos _) hdiv_ge_pow
  have hL_nonneg : 0 ≤ L_log := (Nat.cast_nonneg _).trans hL_ge
  have ha1_le_floor : a + 1 ≤ ⌊L_log⌋₊ := Nat.le_floor hL_ge
  set s : ℕ := ⌊L_log⌋₊ - a
  have hs_pos : 1 ≤ s := by omega
  have hfloor_int : ⌊L_log⌋ - (a : ℤ) = (s : ℤ) := by
    rw [← Int.natCast_floor_eq_floor hL_nonneg, ← Int.ofNat_sub (by omega : a ≤ ⌊L_log⌋₊)]
  set Φ : ℝ := Int.fract L_log
  have hΦ_nn : 0 ≤ Φ := Int.fract_nonneg L_log
  have hs_real : (s : ℝ) = L_log - Φ - (a : ℝ) := by
    have h1 : (s : ℝ) = (⌊L_log⌋₊ : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have h2 : (⌊L_log⌋₊ : ℝ) = (⌊L_log⌋ : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor hL_nonneg
    rw [h1, h2]
    dsimp only [Φ, Int.fract]; ring
  have hprod_eq : γ ^ s * (b₀ / (n : ℝ)) = γ ^ (-(a : ℝ) - Φ) := by
    have hnb_pos : 0 < (n : ℝ) / b₀ := div_pos hnpos hb₀_pos
    have hrpow : γ ^ L_log = (n : ℝ) / b₀ := Real.rpow_logb hγ_pos hγ1.ne' hnb_pos
    have hinv : b₀ / (n : ℝ) = γ ^ (-L_log) := by
      rw [Real.rpow_neg hγ_pos.le, hrpow, inv_div]
    rw [← Real.rpow_natCast γ s, hinv, ← Real.rpow_add hγ_pos, hs_real]
    congr 1; ring
  have hprod_le_a : γ ^ (-(a : ℝ) - Φ) ≤ γ ^ (-(a : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)
  have hhi : f^[s] (1 / 2 + b₀ / (n : ℝ)) ≤ 1 / 2 + γ ^ (-(a : ℝ) - Φ) :=
    (hf.iterate_half_add_le hx_mem s).trans_eq (by rw [hprod_eq])
  have hlo : 1 / 2 + γ ^ (-(a : ℝ) - Φ) * (1 - c_q * γ ^ (-(a : ℝ))) ≤
      f^[s] (1 / 2 + b₀ / (n : ℝ)) := by
    have hq := hquad s (b₀ / (n : ℝ)) hx_mem (hprod_eq ▸ hprod_le_a.trans ha_small)
    rw [mul_assoc c_q, hprod_eq] at hq
    have hfac : 1 - c_q * γ ^ (-(a : ℝ)) ≤ 1 - c_q * γ ^ (-(a : ℝ) - Φ) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hprod_le_a hc_pos.le) 1
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hfac
      (Real.rpow_pos_of_pos hγ_pos _).le) (1 / 2)).trans hq
  exact ⟨hs_pos, hfloor_int, hprod_eq, hlo, hhi⟩

private lemma tendsto_rpow_quarter_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  refine ⟨⌈max B 0 ^ (4 : ℕ)⌉₊ + 1, fun n hn ↦ ?_⟩
  rcases le_or_gt B 0 with hB | hB
  · exact hB.trans (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : B ^ (4 : ℕ) ≤ (n : ℝ) := by
      calc B ^ (4 : ℕ) = max B 0 ^ (4 : ℕ) := by rw [max_eq_left hB.le]
        _ ≤ (⌈max B 0 ^ (4 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    calc B = (B ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hB.le 4) hpow (by positivity)

/-- With high probability (`→ 1` as `n → ∞`), the round-`t_1` majority bias `leadBias` satisfies
`0 < leadBias ≤ n^{3/4}` (`\label{subsec: Proof of T_2}`, lines 892–898). -/
theorem tendsto_measureReal_leadBias_mem_Ioc {f : ℝ → ℝ} {m : ℕ} {β γ d C : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hC : γ ≤ C) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | 0 < leadBias n (t1Round γ C) (X n) ω ∧
        leadBias n (t1Round γ C) (X n) ω ≤ (n : ℝ) ^ (3 / 4 : ℝ)}) atTop (𝓝 1) := by
  set t₁ : ℕ := t1Round γ C
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hC_pos : 0 < C := zero_lt_one.trans (hγ1.trans_le hC)
  have ht₁_pos : 1 ≤ t₁ := Nat.one_le_iff_ne_zero.mpr <|
    (Nat.floor_pos.mpr ((Real.le_logb_iff_rpow_le hγ1 hC_pos).mpr (by simpa using hC))).ne'
  have hv_ne : cltVar γ t₁ ≠ 0 := cltVar_ne_zero hγ1 ht₁_pos
  set ν_lim : Measure ℝ := gaussianReal (cltMean γ d t₁) (cltVar γ t₁)
  let _ := nullSingletonClass_map_abs_gaussianReal (cltMean γ d t₁) hv_ne
  have hconv := tendstoInDistribution_majorityCount_cltNormalized hf hx₀ hX t₁
  have hpolya_le := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htight_single : IsTightMeasureSet ({ν_lim} : Set (Measure ℝ)) := isTightMeasureSet_singleton
  have hnorm_lim := tendsto_measure_norm_gt_of_isTightMeasureSet htight_single
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hnorm_lim.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))))
  let R' : ℝ := max R 1
  have hlim_tail : ν_lim.real {z : ℝ | R' < |z|} ≤ ε / 4 := by
    have hlt := hR R' (le_max_left R 1)
    rw [iSup_singleton] at hlt
    have hle : ν_lim {z : ℝ | R' < |z|} ≤ ENNReal.ofReal (ε / 4) := by
      simpa [Real.norm_eq_abs] using hlt.le
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_rpow_quarter_atTop.eventually (eventually_ge_atTop R'),
    (Metric.tendsto_nhds.mp hpolya_le) (ε / 4) (by positivity)] with n hn hnR hsup
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsup' : sSup (Set.range fun x : ℝ ↦
      |(P n).real {ω | cltNormalized n (majorityCount n (X n) t₁ ω) ≤ x} -
        ν_lim.real {z : ℝ | |z| ≤ x}|) < ε / 4 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hsup)
  clear hsup
  rename' hsup' => hsup
  set Wn : Ω n → ℝ := fun ω ↦ cltNormalized n (majorityCount n (X n) t₁ ω)
  have hWn_ae : AEMeasurable Wn (P n) := by
    have hmaj : majorityCount n (X n) t₁ =
        (fun x : ℝ ↦ max x ((n : ℝ) - x)) ∘ X n t₁ := by ext ω; simp [majorityCount_apply]
    exact (measurable_cltNormalized n).comp_aemeasurable (hmaj ▸
      (continuous_id.max (continuous_const.sub continuous_id)).measurable.comp_aemeasurable
        ((hX n).aemeasurable_eval t₁))
  have hbdd := bddAbove_range_abs_measureReal_le_sub (P n) ν_lim Wn (fun z : ℝ ↦ |z|)
  have hlo_err : (P n).real {ω | Wn ω ≤ 0} ≤ ε / 4 := by
    have hzero : ν_lim.real {z : ℝ | |z| ≤ 0} = 0 := by
      have hset : ({z : ℝ | |z| ≤ 0} : Set ℝ) = {0} := by
        ext z; simp [abs_nonpos_iff]
      let _ := nullSingletonClass_gaussianReal (μ := cltMean γ d t₁) hv_ne
      rw [hset, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    have h1 := (le_csSup hbdd ⟨0, rfl⟩).trans_lt hsup
    dsimp only at h1
    rw [hzero, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    exact h1.le
  have hhi_err : (P n).real {ω | R' < Wn ω} ≤ ε / 2 := by
    have h1 := (le_csSup hbdd ⟨R', rfl⟩).trans_lt hsup
    dsimp only at h1
    have hc1 : (P n).real {ω | R' < Wn ω} = 1 - (P n).real {ω | Wn ω ≤ R'} := by
      have hnull : NullMeasurableSet {ω | Wn ω ≤ R'} (P n) :=
        hWn_ae.nullMeasurable measurableSet_Iic
      have hcomp_set : ({ω : Ω n | Wn ω ≤ R'} : Set (Ω n))ᶜ = {ω | R' < Wn ω} := by
        ext ω; simp
      rw [← hcomp_set, probReal_compl_eq_one_sub₀ hnull]
    have hc2 : ν_lim.real {z : ℝ | R' < |z|} = 1 - ν_lim.real {z : ℝ | |z| ≤ R'} := by
      have hm : MeasurableSet {z : ℝ | |z| ≤ R'} := measurableSet_Iic.preimage measurable_norm
      have hcomp_set : ({z : ℝ | |z| ≤ R'} : Set ℝ)ᶜ = {z | R' < |z|} := by ext z; simp
      rw [← hcomp_set, probReal_compl_eq_one_sub hm]
    have hb := abs_lt.mp h1
    linarith
  have hgood_sub : ({ω : Ω n | 0 < Wn ω ∧ Wn ω ≤ R'} : Set (Ω n)) ⊆
      {ω | 0 < leadBias n t₁ (X n) ω ∧ leadBias n t₁ (X n) ω ≤ (n : ℝ) ^ (3 / 4 : ℝ)} := by
    intro ω ⟨hpos, hle⟩
    dsimp only [Wn] at hpos hle
    rw [cltNormalized_apply, div_pos_iff_of_pos_right hsq_pos] at hpos
    rw [cltNormalized_apply, div_le_iff₀ hsq_pos] at hle
    refine ⟨hpos, hle.trans ?_⟩
    have hsq_eq : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    calc R' * √(n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsq_eq]; exact mul_le_mul_of_nonneg_right hnR (by positivity)
      _ = (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hnpos]; norm_num
  have hgood_prob : 1 - 3 * ε / 4 ≤ (P n).real {ω | 0 < Wn ω ∧ Wn ω ≤ R'} := by
    have hbad_union : ({ω : Ω n | 0 < Wn ω ∧ Wn ω ≤ R'} : Set (Ω n))ᶜ =
        {ω | Wn ω ≤ 0} ∪ {ω | R' < Wn ω} := by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt, not_le]
    have hnull_good : NullMeasurableSet {ω : Ω n | 0 < Wn ω ∧ Wn ω ≤ R'} (P n) :=
      (hWn_ae.nullMeasurable measurableSet_Ioi).inter (hWn_ae.nullMeasurable measurableSet_Iic)
    have hcompl_le : (P n).real ({ω : Ω n | 0 < Wn ω ∧ Wn ω ≤ R'} : Set (Ω n))ᶜ ≤ 3 * ε / 4 := by
      rw [hbad_union]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [probReal_compl_eq_one_sub₀ hnull_good] at hcompl_le
    linarith
  have hprob_le_one : (P n).real
      {ω | 0 < leadBias n t₁ (X n) ω ∧ leadBias n t₁ (X n) ω ≤ (n : ℝ) ^ (3 / 4 : ℝ)} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hprob_ge : 1 - 3 * ε / 4 ≤ (P n).real
      {ω | 0 < leadBias n t₁ (X n) ω ∧ leadBias n t₁ (X n) ω ≤ (n : ℝ) ^ (3 / 4 : ℝ)} :=
    hgood_prob.trans (measureReal_mono hgood_sub)
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- **Lemma 1.10** (macroscopic bias transition at `T_2`): there exist `c > 0`
and `a₀ ∈ ℕ` such that for all `a ≥ a₀` and `C ≥ γ`, with probability tending to `1` as `n → ∞`,
`t₁ ≤ T_2` (`(t1Round γ C : ℤ) ≤ t2RoundInt γ a n (t1Round γ C) (X n) ω`, with
`t2RoundInt - t₁ = (t2Step : ℤ)`) and
`1/2 + γ^{-a - Φ} (1 - c γ^{-a}) ≤ f^{(T_2 - t_1)}(M_{t_1} / n) ≤ 1/2 + γ^{-a - Φ}`. -/
theorem exists_t2_iterate_bounds {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ c > 0, ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ {d C : ℝ}, γ ≤ C →
      ∀ {x₀ : ℕ → ℝ}, IsInitialConfig d x₀ →
      ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
        [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ},
        (∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) →
        Tendsto (fun n : ℕ ↦ (P n).real
          {ω | let t₁ := t1Round γ C
            let Φ := leadLogFract γ n t₁ (X n) ω
            let s := t2Step γ a n t₁ (X n) ω
            (t₁ : ℤ) ≤ t2RoundInt γ a n t₁ (X n) ω ∧
              t2RoundInt γ a n t₁ (X n) ω = (t₁ : ℤ) + (s : ℤ) ∧
              1 / 2 + γ ^ (-(a : ℝ) - Φ) * (1 - c * γ ^ (-(a : ℝ))) ≤
                f^[s] (majorityCount n (X n) t₁ ω / (n : ℝ)) ∧
              f^[s] (majorityCount n (X n) t₁ ω / (n : ℝ)) ≤
                1 / 2 + γ ^ (-(a : ℝ) - Φ)}) atTop (𝓝 1) := by
  obtain ⟨c_q, hc_q, hquad⟩ := hf.exists_quadratic_lower_bound_iterate
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp ((tendsto_gamma_neg hf.gamma_gt_one).eventually
    (Iio_mem_nhds (by positivity : 0 < (2 * c_q + 2)⁻¹)))
  refine ⟨c_q, hc_q, a₀, fun a ha d C hC x₀ hx₀ Ω _ P _ X hX ↦ ?_⟩
  have ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹ := (mem_Iio.mp (ha₀ a ha)).le
  have htend_bias := tendsto_measureReal_leadBias_mem_Ioc hf hC hx₀ hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_bias tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_rpow_quarter_atTop.eventually (eventually_ge_atTop (max 2 (γ ^ (a + 1))))]
    with n hn hn_large
  refine measureReal_mono fun ω ⟨hb₀_pos, hb₀_hi⟩ ↦ ?_
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdet := deterministic_t2_iterate_bounds hf hc_q hquad hn ha_small hn_large hb₀_pos hb₀_hi
  obtain ⟨hs_pos, hfloor_int, _, hlo, hhi⟩ := hdet
  have hmaj_div : majorityCount n (X n) (t1Round γ C) ω / (n : ℝ) =
      1 / 2 + leadBias n (t1Round γ C) (X n) ω / (n : ℝ) := by
    rw [leadBias_apply]; field_simp [hnpos.ne']; ring
  simp only [mem_ofPred_eq]
  rw [leadLogFract_def, t2Step_def, hmaj_div]
  refine ⟨?_, ?_, hlo, hhi⟩
  · rw [t2RoundInt_def]
    have : (1 : ℤ) ≤ ((⌊Real.logb γ ((n : ℝ) / leadBias n (t1Round γ C) (X n) ω)⌋₊ - a : ℕ) : ℤ) :=
      Nat.one_le_cast.mpr hs_pos
    omega
  · rw [t2RoundInt_def]
    omega

/-! ### Uniform Properties of `L` and `U` and Proof of Lemma 2.1 -/

/-- Uniform deterministic properties of `lowerFracVal` (`L`) and `upperFracVal` (`U`) across all
`φ ∈ [0, 1]` (`\label{lem: l and u close}`, lines 580–585, 1536–1579): for every `c > 0` and
`ε > 0`, choosing `a` large, then `b` large, then `C` large guarantees simultaneously for all
`φ ∈ [0, 1]`:
1. `1 / 2 < L ≤ 1 - f^[b](1/2 - γ^{-a - φ}) ≤ U < 1`,
2. `max (1 / 2) (1 - ε) < L`, and
3. `|log_m |ln(1 - U)| - log_m |ln(1 - L)|| ≤ ε`. -/
theorem exists_lowerFracVal_upperFracVal_close_uniform {f : ℝ → ℝ} {m : ℕ} {β γ c : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀,
      ∃ b₀ : ℕ, ∀ b ≥ b₀,
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ φ ∈ Icc (0 : ℝ) 1,
          let L := lowerFracVal f c γ a b C φ
          let U := upperFracVal f γ a b C φ
          1 / 2 < L ∧
            L ≤ 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - φ)) ∧
            1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - φ)) ≤ U ∧
            U < 1 ∧
            1 - ε ≤ L ∧
            |Real.logb (m : ℝ) |Real.log (1 - U)| -
              (Real.logb (m : ℝ) |Real.log (1 - L)|)| ≤ ε := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  obtain ⟨δ₀, hδ₀_pos, huc_h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuous_auxH.continuousOn
      (s := Icc (-1 : ℝ) 2)) (ε / 2) (by positivity)
  let δ' : ℝ := min (δ₀ / 3) (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
  have h2δ'_lt : 2 * δ' < δ₀ := by linarith [min_le_left (δ₀ / 3) (1 / 4)]
  have hδ'_le_quarter : δ' ≤ 1 / 4 := min_le_right _ _
  have hγ_half_δ : γ ^ (-(δ' / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hγ1 (by linarith)
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp ((tendsto_gamma_neg hγ1).eventually
    (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
      (div_pos (sub_pos.mpr hγ_half_δ) hc))))
  obtain ⟨a₂, ha₂⟩ := hf.exists_auxGInnerTerm_sub_auxH_le (A := -1) (B := 2)
    (ε := ε / 4) (by positivity)
  refine ⟨max (max a₁ a₂) 1, fun a ha ↦ ?_⟩
  have ha_ge1 : a₁ ≤ a := ((le_max_left a₁ a₂).trans (le_max_left _ 1)).trans ha
  have ha_ge2 : a₂ ≤ a := ((le_max_right a₁ a₂).trans (le_max_left _ 1)).trans ha
  have ha_pos : 1 ≤ a := (le_max_right _ 1).trans ha
  have hγa_small : γ ^ (-(a : ℝ)) < min (1 / 4) ((1 - γ ^ (-(δ' / 2))) / c) :=
    mem_Iio.mp (ha₁ a ha_ge1)
  have hc_γa_lt : 1 - c * γ ^ (-(a : ℝ)) > γ ^ (-(δ' / 2)) := by
    have hlt := (lt_div_iff₀ hc).mp ((lt_min_iff.mp hγa_small).2)
    linarith
  have hc_γa_pos : 0 < 1 - c * γ ^ (-(a : ℝ)) :=
    (Real.rpow_pos_of_pos hγ_pos _).trans hc_γa_lt
  obtain ⟨ha_half, b₁, hb₁⟩ := ha₂ a ha_ge2
  -- Convergence `f^[b](1/2 + γ^{-a - 1 - δ'}) → 1` as `b → ∞`:
  let u_base : ℝ := 1 / 2 + γ ^ (-(a : ℝ) - 1 - δ')
  have hu_base_mem : u_base ∈ Ioo (1 / 2 : ℝ) 1 := by
    have hpos : 0 < γ ^ (-(a : ℝ) - 1 - δ') := Real.rpow_pos_of_pos hγ_pos _
    have hlt : γ ^ (-(a : ℝ) - 1 - δ') < 1 / 2 :=
      ha_half (1 + δ') ⟨by linarith, by linarith⟩ |> fun h ↦ by
        simpa [show -(a : ℝ) - (1 + δ') = -(a : ℝ) - 1 - δ' by ring] using h
    exact ⟨by dsimp only [u_base]; linarith, by dsimp only [u_base]; linarith⟩
  have htend_one := hf.tendsto_iterate_one ⟨hu_base_mem.1, hu_base_mem.2.le⟩
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp (htend_one.eventually
    (Ioi_mem_nhds (max_lt (by norm_num : (3 / 4 : ℝ) < 1) (sub_lt_self 1 (half_pos hε)))))
  refine ⟨max b₁ b₂, fun b hb ↦ ?_⟩
  have hb_ge1 : b₁ ≤ b := (le_max_left b₁ b₂).trans hb
  have hb_ge2 : b₂ ≤ b := (le_max_right b₁ b₂).trans hb
  have hbase_gt : max (3 / 4) (1 - ε / 2) < f^[b] u_base := mem_Ioi.mp (hb₂ b hb_ge2)
  have hiter_cont : ContinuousOn (f^[b]) (Icc (0 : ℝ) 1) := hf.continuousOn_iterate b
  let argU_hi : ℝ → ℝ := fun φ ↦ 1 / 2 + γ ^ (-(a : ℝ) - φ + δ')
  let argU_lo : ℝ → ℝ := fun φ ↦ 1 / 2 + γ ^ (-(a : ℝ) - φ)
  let argL_hi : ℝ → ℝ := fun φ ↦ 1 / 2 + γ ^ (-(a : ℝ) - φ) * (1 - c * γ ^ (-(a : ℝ)))
  let argL_lo : ℝ → ℝ := fun φ ↦ 1 / 2 + γ ^ (-(a : ℝ) - φ - δ')
  have hargU_hi_Ioo : ∀ φ ∈ Icc (0 : ℝ) 1, argU_hi φ ∈ Ioo (1 / 2 : ℝ) 1 := fun φ hφ ↦ by
    have hpos : 0 < γ ^ (-(a : ℝ) - φ + δ') := Real.rpow_pos_of_pos hγ_pos _
    have hlt : γ ^ (-(a : ℝ) - φ + δ') < 1 / 2 := by
      have h := ha_half (φ - δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      simpa [show -(a : ℝ) - (φ - δ') = -(a : ℝ) - φ + δ' by ring] using h
    exact ⟨by dsimp only [argU_hi]; linarith, by dsimp only [argU_hi]; linarith⟩
  have hargL_lo_Ioo : ∀ φ ∈ Icc (0 : ℝ) 1, argL_lo φ ∈ Ioo (1 / 2 : ℝ) 1 := fun φ hφ ↦ by
    have hpos : 0 < γ ^ (-(a : ℝ) - φ - δ') := Real.rpow_pos_of_pos hγ_pos _
    have hlt : γ ^ (-(a : ℝ) - φ - δ') < 1 / 2 := by
      have h := ha_half (φ + δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      simpa [show -(a : ℝ) - (φ + δ') = -(a : ℝ) - φ - δ' by ring] using h
    exact ⟨by dsimp only [argL_lo]; linarith, by dsimp only [argL_lo]; linarith⟩
  have horder_args : ∀ φ ∈ Icc (0 : ℝ) 1,
      u_base ≤ argL_lo φ ∧ argL_lo φ < argL_hi φ ∧
        argL_hi φ < argU_lo φ ∧ argU_lo φ < argU_hi φ := fun φ hφ ↦ by
    have h1 : u_base ≤ argL_lo φ := by
      dsimp only [u_base, argL_lo]
      linarith [Real.rpow_le_rpow_of_exponent_le hγ1.le
        (show -(a : ℝ) - 1 - δ' ≤ -(a : ℝ) - φ - δ' by linarith [hφ.2])]
    have h2 : argL_lo φ < argL_hi φ := by
      dsimp only [argL_lo, argL_hi]
      have hmul : γ ^ (-(a : ℝ) - φ) * γ ^ (-(δ' / 2)) <
          γ ^ (-(a : ℝ) - φ) * (1 - c * γ ^ (-(a : ℝ))) :=
        mul_lt_mul_of_pos_left hc_γa_lt (Real.rpow_pos_of_pos hγ_pos _)
      rw [← Real.rpow_add hγ_pos] at hmul
      have hlt_exp : γ ^ (-(a : ℝ) - φ - δ') < γ ^ (-(a : ℝ) - φ + -(δ' / 2)) :=
        Real.rpow_lt_rpow_of_exponent_lt hγ1 (by linarith)
      linarith
    have h3 : argL_hi φ < argU_lo φ := by
      dsimp only [argL_hi, argU_lo]
      have h1_lt : 1 - c * γ ^ (-(a : ℝ)) < 1 :=
        sub_lt_self 1 (mul_pos hc (Real.rpow_pos_of_pos hγ_pos _))
      linarith [mul_lt_of_lt_one_right (Real.rpow_pos_of_pos hγ_pos (-(a : ℝ) - φ)) h1_lt]
    have h4 : argU_lo φ < argU_hi φ := by
      dsimp only [argU_lo, argU_hi]
      linarith [Real.rpow_lt_rpow_of_exponent_lt hγ1
        (show -(a : ℝ) - φ < -(a : ℝ) - φ + δ' by linarith)]
    exact ⟨h1, h2, h3, h4⟩
  let gapU : ℝ → ℝ := fun φ ↦ f^[b] (argU_hi φ) - f^[b] (argU_lo φ)
  let gapL : ℝ → ℝ := fun φ ↦ f^[b] (argL_hi φ) - f^[b] (argL_lo φ)
  have hcont_gapU : ContinuousOn gapU (Icc (0 : ℝ) 1) := by
    have hc1 : Continuous argU_hi :=
      continuous_const.add (continuous_const.rpow
        ((continuous_const.sub continuous_id).add continuous_const) fun _ ↦ Or.inl hγ_pos.ne')
    have hc2 : Continuous argU_lo :=
      continuous_const.add (continuous_const.rpow (continuous_const.sub continuous_id)
        fun _ ↦ Or.inl hγ_pos.ne')
    exact (hiter_cont.comp hc1.continuousOn fun φ hφ ↦
      ⟨by linarith [(hargU_hi_Ioo φ hφ).1], (hargU_hi_Ioo φ hφ).2.le⟩).sub
      (hiter_cont.comp hc2.continuousOn fun φ hφ ↦
        ⟨by linarith [(hargL_lo_Ioo φ hφ).1, (horder_args φ hφ).2.1, (horder_args φ hφ).2.2.1],
          ((horder_args φ hφ).2.2.2.trans (hargU_hi_Ioo φ hφ).2).le⟩)
  have hcont_gapL : ContinuousOn gapL (Icc (0 : ℝ) 1) := by
    have hc1 : Continuous argL_hi :=
      continuous_const.add ((continuous_const.rpow (continuous_const.sub continuous_id)
        fun _ ↦ Or.inl hγ_pos.ne').mul continuous_const)
    have hc2 : Continuous argL_lo :=
      continuous_const.add (continuous_const.rpow
        ((continuous_const.sub continuous_id).sub continuous_const) fun _ ↦ Or.inl hγ_pos.ne')
    exact (hiter_cont.comp hc1.continuousOn fun φ hφ ↦
      ⟨by linarith [(hargL_lo_Ioo φ hφ).1, (horder_args φ hφ).2.1],
        (((horder_args φ hφ).2.2.1.trans (horder_args φ hφ).2.2.2).trans
          (hargU_hi_Ioo φ hφ).2).le⟩).sub
      (hiter_cont.comp hc2.continuousOn fun φ hφ ↦
        ⟨by linarith [(hargL_lo_Ioo φ hφ).1], (hargL_lo_Ioo φ hφ).2.le⟩)
  obtain ⟨φ₁, hφ₁_mem, hφ₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, le_rfl, zero_le_one⟩ hcont_gapU
  obtain ⟨φ₂, hφ₂_mem, hφ₂_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, le_rfl, zero_le_one⟩ hcont_gapL
  have hgapU_pos : 0 < gapU φ₁ := by
    have ho := horder_args φ₁ hφ₁_mem
    have hhi_mem := hargU_hi_Ioo φ₁ hφ₁_mem
    have hlo_mem := hargL_lo_Ioo φ₁ hφ₁_mem
    exact sub_pos.mpr ((hf.strictMonoOn_iterate b)
      ⟨by linarith [hlo_mem.1, ho.2.1, ho.2.2.1], (ho.2.2.2.trans hhi_mem.2).le⟩
      ⟨by linarith [hhi_mem.1], hhi_mem.2.le⟩ ho.2.2.2)
  have hgapL_pos : 0 < gapL φ₂ := by
    have ho := horder_args φ₂ hφ₂_mem
    have hhi_mem := hargU_hi_Ioo φ₂ hφ₂_mem
    have hlo_mem := hargL_lo_Ioo φ₂ hφ₂_mem
    exact sub_pos.mpr ((hf.strictMonoOn_iterate b)
      ⟨by linarith [hlo_mem.1], hlo_mem.2.le⟩
      ⟨by linarith [hlo_mem.1, ho.2.1], ((ho.2.2.1.trans ho.2.2.2).trans hhi_mem.2).le⟩ ho.2.1)
  let η : ℝ := min (min (gapU φ₁) (gapL φ₂)) (min (1 / 8) (ε / 2))
  have hη_pos : 0 < η := lt_min (lt_min hgapU_pos hgapL_pos) (lt_min (by norm_num) (by positivity))
  let C₀ : ℝ := max 1 (η ^ (-(4 : ℝ)))
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun C hC φ hφ ↦ ?_⟩
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hC)
  have hC_quarter_le : C ^ (-(1 / 4 : ℝ)) ≤ η := by
    have h1 : η ^ (-(4 : ℝ)) ≤ C := (le_max_right 1 _).trans hC
    calc C ^ (-(1 / 4 : ℝ)) ≤ (η ^ (-(4 : ℝ))) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hη_pos _) h1 (by norm_num)
      _ = η := by rw [← Real.rpow_mul hη_pos.le]; norm_num
  have hC_quarter_pos : 0 < C ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  have ho := horder_args φ hφ
  have hhi_mem := hargU_hi_Ioo φ hφ
  have hlo_mem := hargL_lo_Ioo φ hφ
  have hfb_Uhi_Ioo : f^[b] (argU_hi φ) ∈ Ioo (1 / 2 : ℝ) 1 := by
    have hsym := hf.symm_iterate b (x := argU_hi φ) ⟨by linarith [hhi_mem.1], hhi_mem.2.le⟩
    have hm := hf.mapsTo_iterate_Ioo_half b (x := 1 - argU_hi φ)
      ⟨by linarith [hhi_mem.2], by linarith [hhi_mem.1]⟩
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hfb_order : f^[b] u_base ≤ f^[b] (argL_lo φ) ∧
      f^[b] (argL_lo φ) ≤ f^[b] (argL_hi φ) ∧
      f^[b] (argL_hi φ) ≤ f^[b] (argU_lo φ) ∧
      f^[b] (argU_lo φ) ≤ f^[b] (argU_hi φ) := by
    have hm := (hf.strictMonoOn_iterate b).monotoneOn
    exact ⟨hm ⟨by linarith [hu_base_mem.1], hu_base_mem.2.le⟩
        ⟨by linarith [hlo_mem.1], hlo_mem.2.le⟩ ho.1,
      hm ⟨by linarith [hlo_mem.1], hlo_mem.2.le⟩
        ⟨by linarith [hlo_mem.1, ho.2.1], ((ho.2.2.1.trans ho.2.2.2).trans hhi_mem.2).le⟩
        ho.2.1.le,
      hm ⟨by linarith [hlo_mem.1, ho.2.1], ((ho.2.2.1.trans ho.2.2.2).trans hhi_mem.2).le⟩
        ⟨by linarith [hlo_mem.1, ho.2.1, ho.2.2.1], (ho.2.2.2.trans hhi_mem.2).le⟩
        ho.2.2.1.le,
      hm ⟨by linarith [hlo_mem.1, ho.2.1, ho.2.2.1], (ho.2.2.2.trans hhi_mem.2).le⟩
        ⟨by linarith [hhi_mem.1], hhi_mem.2.le⟩ ho.2.2.2.le⟩
  set L : ℝ := lowerFracVal f c γ a b C φ
  set U : ℝ := upperFracVal f γ a b C φ
  have hmid_eq : 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - φ)) = f^[b] (argU_lo φ) := by
    have hsym := hf.symm_iterate b (x := argU_lo φ)
      ⟨by linarith [hlo_mem.1, ho.2.1, ho.2.2.1], (ho.2.2.2.trans hhi_mem.2).le⟩
    dsimp only [argU_lo] at hsym ⊢
    rw [show (1 : ℝ) - (1 / 2 + γ ^ (-(a : ℝ) - φ)) = 1 / 2 - γ ^ (-(a : ℝ) - φ) by ring] at hsym
    linarith
  have hU_le_hi : U ≤ f^[b] (argU_hi φ) := by
    have hg : gapU φ₁ ≤ gapU φ := hφ₁_min hφ
    have hCq : C ^ (-(1 / 4 : ℝ)) ≤ gapU φ :=
      (hC_quarter_le.trans ((min_le_left _ _).trans (min_le_left _ _))).trans hg
    have hfb_le1 : f^[b] (argU_lo φ) ≤ 1 := hfb_order.2.2.2.trans hfb_Uhi_Ioo.2.le
    have hmul : f^[b] (argU_lo φ) * C ^ (-(1 / 4 : ℝ)) ≤ C ^ (-(1 / 4 : ℝ)) :=
      mul_le_of_le_one_left hC_quarter_pos.le hfb_le1
    have hU_eq : U = f^[b] (argU_lo φ) + f^[b] (argU_lo φ) * C ^ (-(1 / 4 : ℝ)) := by
      dsimp only [U, argU_lo]; rw [upperFracVal_def]; ring
    dsimp only [gapU] at hCq
    linarith [hU_eq, hmul, hCq]
  have hL_ge_lo : f^[b] (argL_lo φ) ≤ L := by
    have hg : gapL φ₂ ≤ gapL φ := hφ₂_min hφ
    have hCq : C ^ (-(1 / 4 : ℝ)) ≤ gapL φ :=
      (hC_quarter_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans hg
    have hfb_le1 : f^[b] (argL_hi φ) ≤ 1 :=
      (hfb_order.2.2.1.trans hfb_order.2.2.2).trans hfb_Uhi_Ioo.2.le
    have hmul : f^[b] (argL_hi φ) * C ^ (-(1 / 4 : ℝ)) ≤ C ^ (-(1 / 4 : ℝ)) :=
      mul_le_of_le_one_left hC_quarter_pos.le hfb_le1
    have hL_eq : L = f^[b] (argL_hi φ) - f^[b] (argL_hi φ) * C ^ (-(1 / 4 : ℝ)) := by
      dsimp only [L, argL_hi]; rw [lowerFracVal_def]; ring
    dsimp only [gapL] at hCq
    linarith [hL_eq, hmul, hCq]
  have hU_lt_one : U < 1 := hU_le_hi.trans_lt hfb_Uhi_Ioo.2
  have hL_gt_half : 1 / 2 < L := by
    have h34 : (3 / 4 : ℝ) < f^[b] u_base := (le_max_left _ _).trans_lt hbase_gt
    linarith [hfb_order.1, hL_ge_lo]
  have hL_ge_one_sub : 1 - ε ≤ L := by
    have h1 : 1 - ε / 2 < f^[b] u_base := (le_max_right _ _).trans_lt hbase_gt
    linarith [hfb_order.1, hL_ge_lo]
  have hfb_Llo_pos : 0 ≤ f^[b] (argL_lo φ) := by
    have h34 : (3 / 4 : ℝ) < f^[b] u_base := (le_max_left _ _).trans_lt hbase_gt
    linarith [hfb_order.1]
  have hL_le_mid : L ≤ 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - φ)) := by
    have hL_eq : L = f^[b] (argL_hi φ) * (1 - C ^ (-(1 / 4 : ℝ))) := by
      dsimp only [L, argL_hi]; rw [lowerFracVal_def]
    rw [hmid_eq, hL_eq]
    have h1 : f^[b] (argL_hi φ) * (1 - C ^ (-(1 / 4 : ℝ))) ≤ f^[b] (argL_hi φ) :=
      mul_le_of_le_one_right (hfb_Llo_pos.trans hfb_order.2.1) (by linarith [hC_quarter_pos])
    exact h1.trans hfb_order.2.2.1
  have hmid_le_U : 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - φ)) ≤ U := by
    have hU_eq : U = f^[b] (argU_lo φ) * (1 + C ^ (-(1 / 4 : ℝ))) := by
      dsimp only [U, argU_lo]; rw [upperFracVal_def]
    rw [hmid_eq, hU_eq]
    exact le_mul_of_one_le_right
      ((hfb_Llo_pos.trans hfb_order.2.1).trans hfb_order.2.2.1) (by linarith [hC_quarter_pos])
  refine ⟨hL_gt_half, hL_le_mid, hmid_le_U, hU_lt_one, hL_ge_one_sub, ?_⟩
  -- Bound `|log_m |ln(1 - U)| - log_m |ln(1 - L)||` via `auxGInnerTerm` at `φ - δ'` and `φ + δ'`:
  let v_small : ℝ := 1 - f^[b] (argU_hi φ)
  let v_large : ℝ := 1 - f^[b] (argL_lo φ)
  have hv_small_eq : v_small = f^[b] (1 / 2 - γ ^ (-(a : ℝ) - (φ - δ'))) := by
    have hsym := hf.symm_iterate b (x := argU_hi φ) ⟨by linarith [hhi_mem.1], hhi_mem.2.le⟩
    dsimp only [v_small, argU_hi] at hsym ⊢
    rw [show (1 : ℝ) - (1 / 2 + γ ^ (-(a : ℝ) - φ + δ')) =
      1 / 2 - γ ^ (-(a : ℝ) - (φ - δ')) by
      rw [show -(a : ℝ) - φ + δ' = -(a : ℝ) - (φ - δ') by ring]; ring] at hsym
    linarith
  have hv_large_eq : v_large = f^[b] (1 / 2 - γ ^ (-(a : ℝ) - (φ + δ'))) := by
    have hsym := hf.symm_iterate b (x := argL_lo φ) ⟨by linarith [hlo_mem.1], hlo_mem.2.le⟩
    dsimp only [v_large, argL_lo] at hsym ⊢
    rw [show (1 : ℝ) - (1 / 2 + γ ^ (-(a : ℝ) - φ - δ')) =
      1 / 2 - γ ^ (-(a : ℝ) - (φ + δ')) by
      rw [show -(a : ℝ) - φ - δ' = -(a : ℝ) - (φ + δ') by ring]; ring] at hsym
    linarith
  have hv_small_pos : 0 < v_small := sub_pos.mpr hfb_Uhi_Ioo.2
  have hv_large_lt : v_large < 1 / 2 := by
    dsimp only [v_large]
    linarith [hfb_order.1, (le_max_left (3 / 4) (1 - ε / 2)).trans_lt hbase_gt]
  have h1U_sandwich : v_small ≤ 1 - U ∧ 1 - U ≤ 1 - L ∧ 1 - L ≤ v_large :=
    ⟨by dsimp only [v_small]; linarith, by linarith, by dsimp only [v_large]; linarith⟩
  have hlog_mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → y < 1 →
      Real.logb (m : ℝ) |Real.log y| ≤ Real.logb (m : ℝ) |Real.log x| := fun {x y} hx hxy hy1 ↦ by
    have hlog_x : Real.log x < 0 := Real.log_neg hx (hxy.trans_lt hy1)
    have hlog_y : Real.log y < 0 := Real.log_neg (hx.trans_le hxy) hy1
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m
    rw [abs_of_neg hlog_x, abs_of_neg hlog_y]
    exact Real.logb_le_logb_of_le hm1 (neg_pos.mpr hlog_y)
      (neg_le_neg (Real.log_le_log hx hxy))
  have hlogU_hi :=
    hlog_mono hv_small_pos h1U_sandwich.1 (by linarith [hL_gt_half, h1U_sandwich.2.1])
  have hlogU_lo := hlog_mono (hv_small_pos.trans_le h1U_sandwich.1)
    (h1U_sandwich.2.1.trans h1U_sandwich.2.2) (hv_large_lt.trans (by norm_num))
  have hlogL_hi := hlog_mono hv_small_pos (h1U_sandwich.1.trans h1U_sandwich.2.1)
    (by linarith [hL_gt_half])
  have hlogL_lo := hlog_mono (by linarith [hU_lt_one]) h1U_sandwich.2.2
    (hv_large_lt.trans (by norm_num))
  have habs_le :
      |Real.logb (m : ℝ) |Real.log (1 - U)| - (Real.logb (m : ℝ) |Real.log (1 - L)|)| ≤
        Real.logb (m : ℝ) |Real.log v_small| - Real.logb (m : ℝ) |Real.log v_large| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm_diff : Real.logb (m : ℝ) |Real.log v_small| - Real.logb (m : ℝ) |Real.log v_large| =
      auxGInnerTerm f m γ a (φ + δ') b - auxGInnerTerm f m γ a (φ - δ') b := by
    rw [hv_small_eq, hv_large_eq, auxGInnerTerm_apply, auxGInnerTerm_apply]; ring
  have hh1 := hb₁ b hb_ge1 (φ - δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hh2 := hb₁ b hb_ge1 (φ + δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hh_uc : |auxH f m γ (φ + δ') - auxH f m γ (φ - δ')| < ε / 2 := by
    have hd := huc_h (φ + δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      (φ - δ') ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      (by rw [Real.dist_eq, show (φ + δ') - (φ - δ') = 2 * δ' by ring,
        abs_of_pos (by positivity)]; exact h2δ'_lt)
    rwa [Real.dist_eq] at hd
  rw [hterm_diff] at habs_le
  set S₁ := 1 + auxGInnerTerm f m γ a (φ - δ') b
  set S₂ := 1 + auxGInnerTerm f m γ a (φ + δ') b
  have hrel : auxGInnerTerm f m γ a (φ + δ') b - auxGInnerTerm f m γ a (φ - δ') b =
      (S₂ - auxH f m γ (φ + δ')) - (S₁ - auxH f m γ (φ - δ')) +
        (auxH f m γ (φ + δ') - auxH f m γ (φ - δ')) := by
    dsimp only [S₁, S₂]; ring
  have hb_s1 := (abs_le.mp hh1).1
  have hb_s2 := (abs_le.mp hh2).2
  have hb_uc := (abs_lt.mp hh_uc).2
  linarith

/-- **Lemma 2.1** (logarithmic closeness of `1 - U` and `1 - L`):
for every `c > 0`, with probability `1 - o⋆(1)` (in fact deterministically once `a`, `b`, `C` are
chosen sufficiently large), `1 / 2 < L ≤ 1 - f^[b](1/2 - γ^{-a - Φ}) ≤ U < 1`, `U, L = 1 - o⋆(1)`,
and `|log_m |ln(1 - U)| - log_m |ln(1 - L)|| = o⋆(1)`. -/
theorem l_and_u_close_holdsWithProbOneSubOStar {f : ℝ → ℝ} {m : ℕ} {β γ c : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hc : 0 < c)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, ℕ → Ω n → ℝ) :
    IsLittleOStar (fun a b C n ↦
      sSup (Set.range fun ω : Ω n ↦
        |Real.logb (m : ℝ) |Real.log (1 - upperFracU f γ a b C n (X n) ω)| -
          (Real.logb (m : ℝ) |Real.log (1 - lowerFracL f c γ a b C n (X n) ω)|)|)) ∧
      HoldsWithProbOneSubOStar (fun _ _ _ n ↦ P n)
        (fun a b C n ↦ {ω : Ω n |
          let L := lowerFracL f c γ a b C n (X n) ω
          let U := upperFracU f γ a b C n (X n) ω
          let Φ := leadLogFract γ n (t1Round γ C) (X n) ω
          1 / 2 < L ∧ L ≤ 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ∧
            1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ≤ U ∧ U < 1}) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ a₀ : ℕ, ∀ a ≥ a₀, ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
          ∀ n : ℕ, ∀ ω : Ω n,
            1 - ε ≤ lowerFracL f c γ a b C n (X n) ω ∧
              upperFracU f γ a b C n (X n) ω < 1 ∧
              |Real.logb (m : ℝ) |Real.log (1 - upperFracU f γ a b C n (X n) ω)| -
                (Real.logb (m : ℝ) |Real.log (1 - lowerFracL f c γ a b C n (X n) ω)|)| ≤ ε) := by
  have hunif : ∀ ε : ℝ, 0 < ε →
      ∃ a₀ : ℕ, ∀ a ≥ a₀, ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
        ∀ n : ℕ, ∀ ω : Ω n,
          let L := lowerFracL f c γ a b C n (X n) ω
          let U := upperFracU f γ a b C n (X n) ω
          let Φ := leadLogFract γ n (t1Round γ C) (X n) ω
          1 / 2 < L ∧ L ≤ 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ∧
            1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ≤ U ∧ U < 1 ∧
            1 - ε ≤ L ∧
            |Real.logb (m : ℝ) |Real.log (1 - U)| -
              (Real.logb (m : ℝ) |Real.log (1 - L)|)| ≤ ε := fun ε hε ↦ by
    obtain ⟨a₀, ha₀⟩ := exists_lowerFracVal_upperFracVal_close_uniform hf hc hε
    refine ⟨a₀, fun a ha ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ := ha₀ a ha
    refine ⟨b₀, fun b hb ↦ ?_⟩
    obtain ⟨C₀, hC₀, hC⟩ := hb₀ b hb
    refine ⟨C₀, hC₀, fun C hC_ge n ω ↦ ?_⟩
    have hmem := leadLogFract_mem_Ico γ n (t1Round γ C) (X n) ω
    simpa only [lowerFracL_def, upperFracU_def] using hC C hC_ge _ ⟨hmem.1, hmem.2.le⟩
  refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
  · rw [isLittleOStar_iff]
    intro ε hε
    obtain ⟨a₀, ha₀⟩ := hunif ε hε
    refine ⟨a₀, fun a ha ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ := ha₀ a ha
    refine ⟨b₀, fun b hb ↦ ?_⟩
    obtain ⟨C₀, hC₀, hC⟩ := hb₀ b hb
    refine ⟨C₀, hC₀, fun C hC_ge ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    by_cases hne : Nonempty (Ω n)
    · obtain ⟨ω₀⟩ := hne
      have hbdd : BddAbove (Set.range fun ω : Ω n ↦
          |Real.logb (m : ℝ) |Real.log (1 - upperFracU f γ a b C n (X n) ω)| -
            (Real.logb (m : ℝ) |Real.log (1 - lowerFracL f c γ a b C n (X n) ω)|)|) :=
        ⟨ε, by rintro _ ⟨ω, rfl⟩; exact (hC C hC_ge n ω).2.2.2.2.2⟩
      have hnn : 0 ≤ sSup (Set.range fun ω : Ω n ↦
          |Real.logb (m : ℝ) |Real.log (1 - upperFracU f γ a b C n (X n) ω)| -
            (Real.logb (m : ℝ) |Real.log (1 - lowerFracL f c γ a b C n (X n) ω)|)|) :=
        le_csSup_of_le hbdd ⟨ω₀, rfl⟩ (abs_nonneg _)
      rw [abs_of_nonneg hnn]
      exact csSup_le ⟨_, ⟨ω₀, rfl⟩⟩ (by rintro _ ⟨ω, rfl⟩; exact (hC C hC_ge n ω).2.2.2.2.2)
    · have : IsEmpty (Ω n) := not_nonempty_iff.mp hne
      simp [Set.range_eq_empty, hε.le]
  · rw [holdsWithProbOneSubOStar_iff]
    intro ε hε
    obtain ⟨a₀, ha₀⟩ := hunif (1 / 4) (by norm_num)
    refine ⟨a₀, fun a ha ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ := ha₀ a ha
    refine ⟨b₀, fun b hb ↦ ?_⟩
    obtain ⟨C₀, hC₀, hC⟩ := hb₀ b hb
    refine ⟨C₀, hC₀, fun C hC_ge ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    have huniv : ({ω : Ω n |
        let L := lowerFracL f c γ a b C n (X n) ω
        let U := upperFracU f γ a b C n (X n) ω
        let Φ := leadLogFract γ n (t1Round γ C) (X n) ω
        1 / 2 < L ∧ L ≤ 1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ∧
          1 - f^[b] (1 / 2 - γ ^ (-(a : ℝ) - Φ)) ≤ U ∧ U < 1} : Set (Ω n)) = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by
        obtain ⟨h1, h2, h3, h4, _, _⟩ := hC C hC_ge n ω
        exact ⟨h1, h2, h3, h4⟩
    rw [huniv, probReal_univ]
    linarith
  · obtain ⟨a₀, ha₀⟩ := hunif ε hε
    refine ⟨a₀, fun a ha ↦ ?_⟩
    obtain ⟨b₀, hb₀⟩ := ha₀ a ha
    refine ⟨b₀, fun b hb ↦ ?_⟩
    obtain ⟨C₀, hC₀, hC⟩ := hb₀ b hb
    exact ⟨C₀, hC₀, fun C hC_ge n ω ↦
      ⟨(hC C hC_ge n ω).2.2.2.2.1, (hC C hC_ge n ω).2.2.2.1, (hC C hC_ge n ω).2.2.2.2.2⟩⟩

/-! ### Lemma 1.11: Linear-Bias Sandwich at `T_3` with Probability `1 - o⋆(1)` -/

/-- Whenever `n / 2 ≤ leadProcess n t₁ X s ω`, `leadProcess` equals `majorityCount` at `t₁ + s`. -/
theorem majorityCount_add_eq_leadProcess_of_half_le {Ω : Type*} (n t₁ s : ℕ) (X : ℕ → Ω → ℝ)
    {ω : Ω} (h : (n : ℝ) / 2 ≤ leadProcess n t₁ X s ω) :
    majorityCount n X (t₁ + s) ω = leadProcess n t₁ X s ω := by
  rw [leadProcess_def] at h ⊢
  rw [majorityCount_apply]
  split_ifs at h ⊢ with h1
  · exact max_eq_left (by linarith)
  · rw [minorityCount_apply] at h ⊢
    exact max_eq_right (by linarith)

/-- Closed-interval Gaussian anti-concentration bound `(gaussianReal μ v).real [a, b] ≤
(√(2 π v))⁻¹ (b - a)` for non-degenerate variance `v ≠ 0`. -/
theorem measureReal_Icc_gaussianReal_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ v).real (Icc a b) ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
  let _ := nullSingletonClass_gaussianReal (μ := μ) hv
  have hunion : Icc a b = {a} ∪ Ioc a b := by
    ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm fun hlt ↦ ⟨hlt, h2⟩,
      by rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, hab⟩, ⟨h1.le, h2⟩]⟩
  have hioc : (gaussianReal μ v).real (Ioc a b) =
      cdf (gaussianReal μ v) b - cdf (gaussianReal μ v) a := by
    have hb_eq : Iic b = Iic a ∪ Ioc a b := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x a).imp id fun hlt ↦ ⟨hlt, hx⟩,
        fun h ↦ h.elim (fun hxa ↦ hxa.trans hab) fun h2 ↦ h2.2⟩
    have hsum := measureReal_union (μ := gaussianReal μ v)
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Iic a) (h2 : _ ∈ Ioc a b) ↦ h2.1.not_ge h1)
      measurableSet_Ioc
    rw [← hb_eq, ← cdf_eq_real, ← cdf_eq_real] at hsum
    linarith
  rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr fun (h : a ∈ Ioc a b) ↦ h.1.ne rfl)
    measurableSet_Ioc, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_add, hioc]
  exact (le_abs_self _).trans ((abs_cdf_gaussianReal_sub_le μ hv b a).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]))

/-- Union-bound probability lower bound for intersections of null-measurable events. -/
theorem measureReal_inter_ge_of_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) {a b : ℝ} (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have hc : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := compl_inter A B
  have hle : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := hc ▸ measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub₀ (hA.inter hB), probReal_compl_eq_one_sub₀ hA,
    probReal_compl_eq_one_sub₀ hB] at hle
  linarith

private lemma coe_scaledCltVar_ge {γ C : ℝ} (hγ : 1 < γ) (hC : 2 * γ ≤ C) :
    3 / (16 * γ ^ 2 * (γ ^ 2 - 1)) ≤ (scaledCltVar γ C : ℝ) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hC_pos : 0 < C := (mul_pos zero_lt_two hγ_pos).trans_le hC
  set t₁ : ℕ := ⌊Real.logb γ C⌋₊
  have hlog_lt : Real.logb γ C < ((t₁ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hC_lt : C < γ ^ (t₁ + 1) := by
    calc C = γ ^ Real.logb γ C := (Real.rpow_logb hγ_pos hγ.ne' hC_pos).symm
      _ < γ ^ ((t₁ + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hγ hlog_lt
      _ = γ ^ (t₁ + 1) := Real.rpow_natCast γ (t₁ + 1)
  have hpow_ge2 : 2 ≤ γ ^ t₁ := by
    have : 2 * γ < γ ^ t₁ * γ := by rw [← pow_succ]; exact hC.trans_lt hC_lt
    exact (lt_of_mul_lt_mul_right this hγ_pos.le).le
  have hsq_ge4 : 4 ≤ γ ^ (2 * t₁) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (γ ^ t₁) ^ 2 := pow_le_pow_left₀ zero_le_two hpow_ge2 2
      _ = γ ^ (2 * t₁) := by rw [← pow_mul, mul_comm]
  have hC_sq_le : C ^ 2 ≤ γ ^ 2 * γ ^ (2 * t₁) := by
    calc C ^ 2 ≤ (γ ^ (t₁ + 1)) ^ 2 := pow_le_pow_left₀ hC_pos.le hC_lt.le 2
      _ = γ ^ (2 * (t₁ + 1)) := by rw [← pow_mul, mul_comm]
      _ = γ ^ 2 * γ ^ (2 * t₁) := by rw [mul_add, mul_one, pow_add, mul_comm]
  rw [scaledCltVar_def, NNReal.coe_div, coe_cltVar_of_gt_one hγ, NNReal.coe_mk]
  have hden_pos : 0 < 4 * (γ ^ 2 - 1) := by nlinarith
  have hnum_ge : (3 / 4) * γ ^ (2 * t₁) ≤ γ ^ (2 * t₁) - 1 := by linarith
  have h1 : ((3 / 4) * γ ^ (2 * t₁)) / (4 * (γ ^ 2 - 1)) / (γ ^ 2 * γ ^ (2 * t₁)) ≤
      (γ ^ (2 * t₁) - 1) / (4 * (γ ^ 2 - 1)) / C ^ 2 :=
    div_le_div₀ (div_nonneg (by linarith) hden_pos.le)
      (div_le_div_of_nonneg_right hnum_ge hden_pos.le) (sq_pos_of_pos hC_pos) hC_sq_le
  refine le_trans (le_of_eq ?_) h1
  have hpow_ne : γ ^ (2 * t₁) ≠ 0 := pow_ne_zero _ hγ_pos.ne'
  have hγ2_ne : γ ^ 2 ≠ 0 := pow_ne_zero _ hγ_pos.ne'
  field_simp [hpow_ne, hγ2_ne, hden_pos.ne']
  ring

/-- Deterministic fiber sandwich on `middlePhasePathEvent`: if `m₀ ∈ (n/2, n]` has bias
`b₀ = m₀ - n / 2` satisfying `C^{-1/4} * c * γ^{-a + b} * C * √n ≤ b₀ ≤ n^{3/4}` with
`c ≥ max c_q (2 * middleConst γ)`, `c * γ^{-a} < 1`, `1 / 2 < L`, and `U < 1`, then every path `w`
in `middlePhasePathEvent f γ C n` starting at `w 0 = m₀` satisfies `L * n ≤ w s₃ ≤ U * n` at
`s₃ = ⌊log_γ (n / b₀)⌋₊ - a + b` and remains strictly unabsorbed (`0 < w r < n`) for all
`r ≤ s₃`. -/
theorem middlePhasePathEvent_t3_sandwich {f : ℝ → ℝ} {m : ℕ} {β γ c_q c : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hc_q : 0 < c_q)
    (hquad : ∀ (t : ℕ), ∀ x ∈ Icc (0 : ℝ) (1 / 2), γ ^ t * x ≤ (2 * c_q + 2)⁻¹ →
      1 / 2 + γ ^ t * x * (1 - c_q * γ ^ t * x) ≤ f^[t] (1 / 2 + x))
    (hc_ge_q : c_q ≤ c) (hc_ge_mid : 2 * middleConst γ ≤ c)
    {a b n : ℕ} (hn : 1 ≤ n) (ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹)
    (ha_quarter : γ ^ (-(a : ℝ)) < 1 / 2) (hc_small : c * γ ^ (-(a : ℝ)) < 1)
    (hn_large : max 2 (γ ^ (a + 1)) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    {C : ℝ} (hC : 1 ≤ C) {m₀ : ℝ} (hm₀_le_n : m₀ ≤ (n : ℝ))
    (hb₀_lo : C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * C * √(n : ℝ) ≤ m₀ - (n : ℝ) / 2)
    (hb₀_hi : m₀ - (n : ℝ) / 2 ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hL_gt_half : 1 / 2 <
      lowerFracVal f c γ a b C (Int.fract (Real.logb γ ((n : ℝ) / (m₀ - (n : ℝ) / 2)))))
    (hU_lt_one :
      upperFracVal f γ a b C (Int.fract (Real.logb γ ((n : ℝ) / (m₀ - (n : ℝ) / 2)))) < 1)
    {w : ℕ → ℝ} (hw0 : w 0 = m₀) (hw_mid : w ∈ middlePhasePathEvent f γ C n) :
    let b₀ := m₀ - (n : ℝ) / 2
    let Φ := Int.fract (Real.logb γ ((n : ℝ) / b₀))
    let s₃ := ⌊Real.logb γ ((n : ℝ) / b₀)⌋₊ - a + b
    let L := lowerFracVal f c γ a b C Φ
    let U := upperFracVal f γ a b C Φ
    1 ≤ s₃ ∧ L * (n : ℝ) ≤ w s₃ ∧ w s₃ ≤ U * (n : ℝ) ∧
      ∀ r ≤ s₃, 0 < w r ∧ w r < (n : ℝ) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hc_pos : 0 < c := hc_q.trans_le hc_ge_q
  set b₀ : ℝ := m₀ - (n : ℝ) / 2
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le (by positivity) hb₀_lo
  obtain ⟨hs_pos, _, hprod_eq, hlo_s, hhi_s⟩ :=
    deterministic_t2_iterate_bounds hf hc_q hquad hn ha_small hn_large hb₀_pos hb₀_hi
  set L_log : ℝ := Real.logb γ ((n : ℝ) / b₀)
  set s : ℕ := ⌊L_log⌋₊ - a
  set s₃ : ℕ := s + b
  set Φ : ℝ := Int.fract L_log
  have hs₃_pos : 1 ≤ s₃ := by omega
  have hm₀_div_eq : m₀ / (n : ℝ) = 1 / 2 + b₀ / (n : ℝ) := by
    dsimp only [b₀]; field_simp [hnpos.ne']; ring
  have hm₀_half_one : m₀ / (n : ℝ) ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by rw [hm₀_div_eq]; linarith [div_pos hb₀_pos hnpos], (div_le_one hnpos).mpr hm₀_le_n⟩
  have hm₀_div_Icc : m₀ / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hm₀_half_one.1], hm₀_half_one.2⟩
  have hΦ_nn : 0 ≤ Φ := Int.fract_nonneg L_log
  have hγ_aΦ_pos : 0 < γ ^ (-(a : ℝ) - Φ) := Real.rpow_pos_of_pos hγ_pos _
  have hγ_aΦ_lt : γ ^ (-(a : ℝ) - Φ) < 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)).trans_lt ha_quarter
  set u_lo : ℝ := 1 / 2 + γ ^ (-(a : ℝ) - Φ) * (1 - c * γ ^ (-(a : ℝ)))
  set u_hi : ℝ := 1 / 2 + γ ^ (-(a : ℝ) - Φ)
  have hu_lo_Icc : u_lo ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [u_lo]; nlinarith
    · dsimp only [u_lo]; nlinarith [Real.rpow_pos_of_pos hγ_pos (-(a : ℝ))]
  have hu_hi_half_one : u_hi ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨by dsimp only [u_hi]; linarith, by dsimp only [u_hi]; linarith⟩
  have hu_hi_Icc : u_hi ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu_hi_half_one.1], hu_hi_half_one.2⟩
  have hlo_s_c : u_lo ≤ f^[s] (m₀ / (n : ℝ)) := by
    rw [hm₀_div_eq]
    have hfac : 1 - c * γ ^ (-(a : ℝ)) ≤ 1 - c_q * γ ^ (-(a : ℝ)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hc_ge_q (Real.rpow_pos_of_pos hγ_pos _).le) 1
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hfac hγ_aΦ_pos.le) (1 / 2)).trans hlo_s
  have hhi_s_c : f^[s] (m₀ / (n : ℝ)) ≤ u_hi := by rwa [hm₀_div_eq]
  have hs₃_iter : f^[s₃] (m₀ / (n : ℝ)) = f^[b] (f^[s] (m₀ / (n : ℝ))) := by
    dsimp only [s₃]; rw [Nat.add_comm s b, Function.iterate_add_apply]
  have hfs_Icc : f^[s] (m₀ / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := hf.mapsTo_iterate s hm₀_div_Icc
  have hlo_s₃ : f^[b] u_lo ≤ f^[s₃] (m₀ / (n : ℝ)) :=
    hs₃_iter ▸ (hf.strictMonoOn_iterate b).monotoneOn hu_lo_Icc hfs_Icc hlo_s_c
  have hhi_s₃ : f^[s₃] (m₀ / (n : ℝ)) ≤ f^[b] u_hi :=
    hs₃_iter ▸ (hf.strictMonoOn_iterate b).monotoneOn hfs_Icc hu_hi_Icc hhi_s_c
  have hmono_t : Monotone (fun t : ℕ ↦ f^[t] (m₀ / (n : ℝ))) :=
    monotone_nat_of_le_succ fun t ↦ by
      have ht_mem := hf.mapsTo_iterate_Icc_half_one t hm₀_half_one
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le ht_mem.1 with heq | hgt
      · rw [← heq, hf.apply_half]
      · rcases eq_or_lt_of_le ht_mem.2 with heq1 | hlt1
        · rw [heq1, hf.apply_one]
        · exact (hf.self_lt_apply ⟨hgt, hlt1⟩).le
  have hγs3_b0 : γ ^ s₃ * b₀ ≤ γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ) := by
    have h1 : γ ^ s₃ * b₀ = (γ ^ s * (b₀ / (n : ℝ))) * γ ^ b * (n : ℝ) := by
      dsimp only [s₃]; rw [pow_add]
      calc γ ^ s * γ ^ b * b₀ = γ ^ s * (b₀ / (n : ℝ) * (n : ℝ)) * γ ^ b := by
            rw [div_mul_cancel₀ _ hnpos.ne']; ring
        _ = (γ ^ s * (b₀ / (n : ℝ))) * γ ^ b * (n : ℝ) := by ring
    rw [h1, hprod_eq, ← Real.rpow_natCast γ b]
    have hle_a : γ ^ (-(a : ℝ) - Φ) ≤ γ ^ (-(a : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)
    calc γ ^ (-(a : ℝ) - Φ) * γ ^ (b : ℝ) * (n : ℝ)
        ≤ γ ^ (-(a : ℝ)) * γ ^ (b : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_a (Real.rpow_pos_of_pos hγ_pos _).le) hnpos.le
      _ = γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ) := by rw [← Real.rpow_add hγ_pos]
  have hC_pow : √C * C ^ (1 / 4 : ℝ) = C ^ (-(1 / 4 : ℝ)) * C := by
    have h1 : √C * C ^ (1 / 4 : ℝ) = C ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hC_pos]; norm_num
    have h2 : C ^ (-(1 / 4 : ℝ)) * C = C ^ (3 / 4 : ℝ) := by
      calc C ^ (-(1 / 4 : ℝ)) * C = C ^ (-(1 / 4 : ℝ)) * C ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = C ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hC_pos]; norm_num
    exact h1.trans h2.symm
  have hC_inv : C ^ (1 / 4 : ℝ) * C ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hC_pos]; norm_num
  have herr_s3 : middleConst γ * γ ^ s₃ * √(C * (n : ℝ)) ≤
      1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hb₀_pos
    rw [Real.sqrt_mul hC_pos.le (n : ℝ)]
    have hmid_nn : 0 ≤ middleConst γ := by rw [middleConst_apply]; positivity
    calc middleConst γ * γ ^ s₃ * (√C * √(n : ℝ)) * b₀
        = middleConst γ * (γ ^ s₃ * b₀) * √C * √(n : ℝ) := by ring
      _ ≤ (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ) := by
          have hmc : middleConst γ ≤ c / 2 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hmc hγs3_b0 (by positivity) (by positivity))
            (Real.sqrt_nonneg C)) hsq_pos.le
      _ = (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) *
            ((√C * C ^ (1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * √(n : ℝ)) := by
          calc (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ)
              = (c / 2) * (γ ^ (-(a : ℝ) + (b : ℝ)) * (n : ℝ)) * √C * √(n : ℝ) *
                  (C ^ (1 / 4 : ℝ) * C ^ (-(1 / 4 : ℝ))) := by rw [hC_inv, mul_one]
            _ = (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) *
                  ((√C * C ^ (1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ)) * √(n : ℝ)) := by ring
      _ ≤ (1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ)) * b₀ := by
          rw [hC_pow]
          exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) hb₀_lo) (by positivity)
  have hstep_err : ∀ r ≤ s₃,
      |w r - f^[r] (m₀ / (n : ℝ)) * (n : ℝ)| ≤ 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
    intro r hr
    have hmr := mem_iInter.mp (middlePhasePathEvent_def f γ C n ▸ hw_mid) r
    simp only [mem_ofPred_eq, hw0, projIcc_of_mem zero_le_one hm₀_div_Icc] at hmr
    have hmid_nn : 0 ≤ middleConst γ := by rw [middleConst_apply]; positivity
    exact hmr.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hγ1.le hr) hmid_nn)
      (Real.sqrt_nonneg _)).trans herr_s3)
  have hfu_lo_Icc : f^[b] u_lo ∈ Icc (0 : ℝ) 1 := hf.mapsTo_iterate b hu_lo_Icc
  have hfu_hi_half : 1 / 2 ≤ f^[b] u_hi := (hf.mapsTo_iterate_Icc_half_one b hu_hi_half_one).1
  have hCq_pos : 0 < C ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  rw [lowerFracVal_def] at hL_gt_half
  have h1Cq_pos : 0 < 1 - C ^ (-(1 / 4 : ℝ)) := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hfu_lo_Icc.1 hle]
  have hCq_lt_half : C ^ (-(1 / 4 : ℝ)) < 1 / 2 := by
    have hle1 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) ≤ 1 * (1 - C ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hfu_lo_Icc.2 h1Cq_pos.le
    linarith
  have hfu_lo_gt_half : 1 / 2 < f^[b] u_lo := by
    have hle2 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) ≤ f^[b] u_lo * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hfu_lo_Icc.1
    linarith
  have habs_s₃ := abs_le.mp (hstep_err s₃ le_rfl)
  refine ⟨hs₃_pos, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [lowerFracVal_def]
    have hm1 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
        f^[b] u_lo * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfu_lo_gt_half.le hCq_pos.le) hnpos.le
    have hm2 : f^[b] u_lo * (n : ℝ) ≤ f^[s₃] (m₀ / (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hlo_s₃ hnpos.le
    have hm3 : f^[b] u_lo * (1 - C ^ (-(1 / 4 : ℝ))) * (n : ℝ) =
        f^[b] u_lo * (n : ℝ) - f^[b] u_lo * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by ring
    linarith [habs_s₃.1]
  · rw [upperFracVal_def]
    have hm1 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
        f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfu_hi_half hCq_pos.le) hnpos.le
    have hm2 : f^[s₃] (m₀ / (n : ℝ)) * (n : ℝ) ≤ f^[b] u_hi * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hhi_s₃ hnpos.le
    have hm3 : f^[b] u_hi * (1 + C ^ (-(1 / 4 : ℝ))) * (n : ℝ) =
        f^[b] u_hi * (n : ℝ) + f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by ring
    linarith [habs_s₃.2]
  · have habs_r := abs_le.mp (hstep_err r hr)
    have hfr_lo : 1 / 2 ≤ f^[r] (m₀ / (n : ℝ)) :=
      (hf.mapsTo_iterate_Icc_half_one r hm₀_half_one).1
    have hfr_hi : f^[r] (m₀ / (n : ℝ)) ≤ f^[b] u_hi := (hmono_t hr).trans hhi_s₃
    refine ⟨?_, ?_⟩
    · have hm1 : 1 / 2 * (n : ℝ) ≤ f^[r] (m₀ / (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfr_lo hnpos.le
      have hm2 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) < 1 / 4 * (n : ℝ) := by
        have : 1 / 2 * C ^ (-(1 / 4 : ℝ)) < 1 / 4 := by linarith
        exact mul_lt_mul_of_pos_right this hnpos
      linarith [habs_r.1]
    · have hm1 : f^[r] (m₀ / (n : ℝ)) * (n : ℝ) ≤ f^[b] u_hi * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hfr_hi hnpos.le
      have hm2 : 1 / 2 * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) ≤
          f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfu_hi_half hCq_pos.le) hnpos.le
      have hm3 : f^[b] u_hi * (n : ℝ) + f^[b] u_hi * C ^ (-(1 / 4 : ℝ)) * (n : ℝ) =
          upperFracVal f γ a b C Φ * (n : ℝ) := by rw [upperFracVal_def]; ring
      have hm4 : upperFracVal f γ a b C Φ * (n : ℝ) < 1 * (n : ℝ) :=
        mul_lt_mul_of_pos_right hU_lt_one hnpos
      linarith [habs_r.2]

/-- **Lemma 1.11** (round-`T_3` macroscopic sandwich): there exists
`c > 0` such that with probability `1 - o⋆(1)` (as `n → ∞`, then `C → ∞`, then `b → ∞`, then
`a → ∞`), `L, U ∈ (1/2, 1)`, `L n ≤ leadProcess n t₁ (X n) (T_3 - t₁) ω ≤ U n`,
`M_{T_3} = leadProcess n t₁ (X n) (T_3 - t₁)`, and `leadProcess` remains strictly unabsorbed
(`0 < leadProcess_r < n`) for all `0 ≤ r ≤ T_3 - t₁`. -/
theorem exists_t3_sandwich_holdsWithProbOneSubOStar {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ c > 0, ∀ {d : ℝ} {x₀ : ℕ → ℝ}, IsInitialConfig d x₀ →
      ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
        [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ},
        (∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) →
        HoldsWithProbOneSubOStar (fun _ _ _ n ↦ P n) fun a b C n ↦
          {ω : Ω n |
            let t₁ := t1Round γ C
            let s₃ := t3Step γ a b n t₁ (X n) ω
            let L := lowerFracL f c γ a b C n (X n) ω
            let U := upperFracU f γ a b C n (X n) ω
            1 ≤ s₃ ∧
              t2RoundInt γ a n t₁ (X n) ω + (b : ℤ) = (t₁ : ℤ) + (s₃ : ℤ) ∧
              L ∈ Ioo (1 / 2 : ℝ) 1 ∧ U ∈ Ioo (1 / 2 : ℝ) 1 ∧
              L * (n : ℝ) ≤ leadProcess n t₁ (X n) s₃ ω ∧
              leadProcess n t₁ (X n) s₃ ω ≤ U * (n : ℝ) ∧
              majorityCount n (X n) (t₁ + s₃) ω = leadProcess n t₁ (X n) s₃ ω ∧
              ∀ r ≤ s₃, 0 < leadProcess n t₁ (X n) r ω ∧ leadProcess n t₁ (X n) r ω < (n : ℝ)} := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  obtain ⟨c_q, hc_q, hquad⟩ := hf.exists_quadratic_lower_bound_iterate
  let c : ℝ := max c_q (2 * middleConst γ)
  have hc_pos : 0 < c := hc_q.trans_le (le_max_left _ _)
  refine ⟨c, hc_pos, fun {d x₀} hx₀ {Ω} _ {P} _ {X} hX ↦ ?_⟩
  rw [holdsWithProbOneSubOStar_iff]
  intro ε hε
  obtain ⟨a₁, ha₁⟩ := exists_lowerFracVal_upperFracVal_close_uniform hf hc_pos
    (ε := 1 / 4) (by norm_num)
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.mp ((tendsto_gamma_neg hγ1).eventually
    (Iio_mem_nhds (lt_min (lt_min (by positivity : 0 < (2 * c_q + 2)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2)) (inv_pos.mpr hc_pos))))
  refine ⟨max a₁ a₂, fun a ha ↦ ?_⟩
  have ha_small0 : γ ^ (-(a : ℝ)) < min (min ((2 * c_q + 2)⁻¹) (1 / 2)) c⁻¹ :=
    mem_Iio.mp (ha₂ a ((le_max_right a₁ a₂).trans ha))
  have ha_small : γ ^ (-(a : ℝ)) ≤ (2 * c_q + 2)⁻¹ :=
    ((lt_min_iff.mp (lt_min_iff.mp ha_small0).1).1).le
  have ha_quarter : γ ^ (-(a : ℝ)) < 1 / 2 := (lt_min_iff.mp (lt_min_iff.mp ha_small0).1).2
  have hc_small : c * γ ^ (-(a : ℝ)) < 1 := by
    have hlt := mul_lt_mul_of_pos_left (lt_min_iff.mp ha_small0).2 hc_pos
    rwa [mul_inv_cancel₀ hc_pos.ne'] at hlt
  obtain ⟨b₀, hb₀⟩ := ha₁ a ((le_max_left a₁ a₂).trans ha)
  refine ⟨b₀, fun b hb ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hLU_unif⟩ := hb₀ b hb
  let v_min : ℝ := 3 / (16 * γ ^ 2 * (γ ^ 2 - 1))
  have hv_min_pos : 0 < v_min :=
    div_pos (by norm_num) (mul_pos (by positivity) (by nlinarith))
  let K : ℝ := (√(2 * Real.pi * v_min))⁻¹ * (2 * c * γ ^ (-(a : ℝ) + (b : ℝ)))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C₂, hC₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (Iio_mem_nhds (div_pos (by positivity : 0 < ε / 4) hK_pos)))
  let ε_exp : ℝ := min (ε / 4) (1 / 2)
  have hε_exp_pos : 0 < ε_exp := lt_min (by positivity) (by norm_num)
  let C₀ : ℝ := max (max C₁ C₂) (max (2 * γ) (-Real.log ε_exp + 1))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC₁_pos ((le_max_left C₁ C₂).trans (le_max_left _ _))
  refine ⟨C₀, hC₀_pos, fun C hC_ge ↦ ?_⟩
  have hC_ge1_lu : C₁ ≤ C := ((le_max_left C₁ C₂).trans (le_max_left _ _)).trans hC_ge
  have hC_ge2 : C₂ ≤ C := ((le_max_right C₁ C₂).trans (le_max_left _ _)).trans hC_ge
  have hC_2γ : 2 * γ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC_ge
  have hC_log : -Real.log ε_exp + 1 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC_ge
  have hC_ge1 : 1 ≤ C := by linarith
  have hC_γ : γ ≤ C := by linarith
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  set t₁ : ℕ := t1Round γ C
  have ht₁_pos : 1 ≤ t₁ := Nat.one_le_iff_ne_zero.mpr <|
    (Nat.floor_pos.mpr ((Real.le_logb_iff_rpow_le hγ1 hC_pos).mpr (by simpa using hC_γ))).ne'
  set r : ℝ := C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a : ℝ) + (b : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  set ν_C : Measure ℝ := gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C)
  have hvC_ge : v_min ≤ (scaledCltVar γ C : ℝ) := coe_scaledCltVar_ge hγ1 hC_2γ
  have hvC_ne : scaledCltVar γ C ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hvC_ge; linarith
  have hgauss_ge : 1 - ε / 4 ≤ ν_C.real {z : ℝ | r ≤ |z|} := by
    have hcompl_sub : ({z : ℝ | r ≤ |z|} : Set ℝ)ᶜ ⊆ Icc (-r) r := fun z hz ↦ by
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz; exact abs_lt.mp hz |>.imp le_of_lt le_of_lt
    have hmeas_ge : MeasurableSet {z : ℝ | r ≤ |z|} := measurableSet_Ici.preimage measurable_norm
    have hcompl_le : ν_C.real ({z : ℝ | r ≤ |z|} : Set ℝ)ᶜ ≤ ε / 4 := by
      calc ν_C.real ({z : ℝ | r ≤ |z|} : Set ℝ)ᶜ
          ≤ ν_C.real (Icc (-r) r) := measureReal_mono hcompl_sub
        _ ≤ (√(2 * Real.pi * (scaledCltVar γ C : ℝ)))⁻¹ * (r - -r) :=
            measureReal_Icc_gaussianReal_le _ hvC_ne (by linarith)
        _ ≤ (√(2 * Real.pi * v_min))⁻¹ * (2 * r) := by
            rw [sub_neg_eq_add, ← two_mul]
            refine mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvC_ge (by positivity))))
              (by positivity)
        _ = K * C ^ (-(1 / 4 : ℝ)) := by dsimp only [K, r]; ring
        _ ≤ K * ((ε / 4) / K) :=
            mul_le_mul_of_nonneg_left (mem_Iio.mp (hC₂ C hC_ge2)).le hK_pos.le
        _ = ε / 4 := mul_div_cancel₀ _ hK_pos.ne'
    rw [probReal_compl_eq_one_sub hmeas_ge] at hcompl_le
    linarith
  have hexp_le : Real.exp (-C) ≤ ε / 4 := by
    calc Real.exp (-C) ≤ Real.exp (Real.log ε_exp) := Real.exp_le_exp.mpr (by linarith)
      _ = ε_exp := Real.exp_log hε_exp_pos
      _ ≤ ε / 4 := min_le_left _ _
  have hclt_ev := (Metric.tendsto_nhds.mp
    (tendsto_sSup_majorityCount_sub_gaussian hf hC_γ hx₀ hX)) (ε / 4) (by positivity)
  have hbias_ev := (Metric.tendsto_nhds.mp
    (tendsto_measureReal_leadBias_mem_Ioc hf hC_γ hx₀ hX)) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (1 : ℕ)).and <|
      (tendsto_rpow_quarter_atTop.eventually (eventually_ge_atTop (max 2 (γ ^ (a + 1))))).and <|
        hclt_ev.and hbias_ev
  refine ⟨N, fun n hnN ↦ ?_⟩
  obtain ⟨hn1, hn_large, hclt_n, hbias_n⟩ := hN n hnN
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hae_maj_meas : AEMeasurable (majorityCount n (X n) t₁) (P n) := by
    have hcomp : majorityCount n (X n) t₁ =
        (fun x : ℝ ↦ max x ((n : ℝ) - x)) ∘ X n t₁ := by ext ω; simp [majorityCount_apply]
    rw [hcomp]
    exact (continuous_id.max (continuous_const.sub continuous_id)).measurable.comp_aemeasurable
      ((hX n).aemeasurable_eval t₁)
  have hae_bias_meas : AEMeasurable (leadBias n t₁ (X n)) (P n) :=
    hae_maj_meas.sub_const ((n : ℝ) / 2)
  let A₁ : Set (Ω n) := {ω | r * C * √(n : ℝ) ≤ leadBias n t₁ (X n) ω}
  let A₂ : Set (Ω n) :=
    {ω | 0 < leadBias n t₁ (X n) ω ∧ leadBias n t₁ (X n) ω ≤ (n : ℝ) ^ (3 / 4 : ℝ)}
  let A₃ : Set (Ω n) :=
    {ω | (fun s ↦ leadProcess n t₁ (X n) s ω) ∈ middlePhasePathEvent f γ C n}
  let A₄ : Set (Ω n) := {ω | majorityCount n (X n) t₁ ω ≤ (n : ℝ)}
  have hA₁_null : NullMeasurableSet A₁ (P n) := hae_bias_meas.nullMeasurable measurableSet_Ici
  have hA₂_null : NullMeasurableSet A₂ (P n) :=
    (hae_bias_meas.nullMeasurable measurableSet_Ioi).inter
      (hae_bias_meas.nullMeasurable measurableSet_Iic)
  have hA₃_null : NullMeasurableSet A₃ (P n) :=
    (hX n).nullMeasurableSet_leadProcess_mem t₁
      (measurableSet_middlePhasePathEvent hf.mapsTo hf.continuousOn γ C n)
  have hA₄_null : NullMeasurableSet A₄ (P n) := hae_maj_meas.nullMeasurable measurableSet_Iic
  have hA₁_prob : 1 - ε / 2 ≤ (P n).real A₁ := by
    have hclt_lt : sSup (Set.range fun x : ℝ ↦
        |(P n).real {ω | x ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} -
          ν_C.real {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}|) < ε / 4 :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hclt_n)
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |(P n).real {ω | x ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} -
          ν_C.real {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}|) :=
      ⟨2, by rintro _ ⟨x, rfl⟩; exact (abs_sub _ _).trans (by
        have h1 : (P n).real {ω | x ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have h2 : ν_C.real {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
    have hpt := (le_csSup hbdd ⟨(n : ℝ) / 2 + r * C * √(n : ℝ), rfl⟩).trans_lt hclt_lt
    have hs1 : ({ω : Ω n | (n : ℝ) / 2 + r * C * √(n : ℝ) ≤
        majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} : Set (Ω n)) = A₁ := by
      ext ω; simp only [A₁, leadBias_apply, t₁, t1Round_apply, mem_ofPred_eq]; constructor <;>
        (intro h; linarith)
    have hs2 : ({z : ℝ | (n : ℝ) / 2 + r * C * √(n : ℝ) ≤
        (n : ℝ) / 2 + |z| * C * √(n : ℝ)} : Set ℝ) = {z | r ≤ |z|} := by
      ext z; simp only [mem_ofPred_eq]
      have hCsq_pos : 0 < C * √(n : ℝ) := mul_pos hC_pos hsq_pos
      exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hCsq_pos,
        fun h ↦ by linarith [mul_le_mul_of_nonneg_right h hCsq_pos.le]⟩
    dsimp only at hpt
    rw [hs1, hs2] at hpt
    linarith [(abs_lt.mp hpt).1]
  have hA₂_prob : 1 - ε / 4 ≤ (P n).real A₂ := by
    rw [Real.dist_eq] at hbias_n
    linarith [(abs_lt.mp hbias_n).1]
  have hA₃_prob : 1 - ε / 4 ≤ (P n).real A₃ :=
    (sub_le_sub_left hexp_le 1).trans
      ((hX n).measureReal_leadProcess_mem_middlePhasePathEvent_ge hf hn1 ht₁_pos hC_ge1)
  have hA₄_prob : 1 - 0 ≤ (P n).real A₄ := by
    have hae : A₄ =ᵐ[P n] Set.univ := by
      filter_upwards [(hX n).exists_nat_eq_ae ht₁_pos] with ω ⟨k, hk_le, hEq⟩
      simp only [mem_univ, iff_true]
      rw [mem_ofPred_eq, majorityCount_apply, hEq]
      exact max_le (Nat.cast_le.mpr hk_le) (sub_le_self _ (Nat.cast_nonneg k))
    rw [sub_zero, measureReal_congr hae, probReal_univ]
  have hinter_prob : 1 - ε ≤ (P n).real (((A₁ ∩ A₂) ∩ A₃) ∩ A₄) := by
    have h12 := measureReal_inter_ge_of_ge hA₁_null hA₂_null hA₁_prob hA₂_prob
    have h123 := measureReal_inter_ge_of_ge (hA₁_null.inter hA₂_null) hA₃_null h12 hA₃_prob
    have h1234 := measureReal_inter_ge_of_ge ((hA₁_null.inter hA₂_null).inter hA₃_null)
      hA₄_null h123 hA₄_prob
    linarith
  refine hinter_prob.trans (measureReal_mono fun ω ⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩ ↦ ?_)
  have hmem_Φ := leadLogFract_mem_Ico γ n t₁ (X n) ω
  obtain ⟨hL_gt, _, _, hU_lt, _, _⟩ := hLU_unif C hC_ge1_lu _ ⟨hmem_Φ.1, hmem_Φ.2.le⟩
  have hdet_t2 := deterministic_t2_iterate_bounds hf hc_q hquad hn1 ha_small hn_large hω2.1 hω2.2
  have hsand := middlePhasePathEvent_t3_sandwich hf hc_q hquad (le_max_left _ _) (le_max_right _ _)
    hn1 ha_small ha_quarter hc_small hn_large hC_ge1 hω4 hω1 hω2.2 hL_gt hU_lt
    (leadProcess_zero n t₁ (X n) ω) hω3
  obtain ⟨hs₃_pos, hL_le, hU_ge, hunabs⟩ := hsand
  have hL_lt1 : lowerFracL f c γ a b C n (X n) ω < 1 := by
    rw [lowerFracL_def]
    have hle := hL_le.trans hU_ge
    exact lt_of_mul_lt_mul_right (hle.trans_lt (mul_lt_mul_of_pos_right hU_lt hnpos)) hnpos.le
  have hU_gt_half : 1 / 2 < upperFracU f γ a b C n (X n) ω := by
    rw [upperFracU_def]
    have hle := hL_le.trans hU_ge
    exact lt_of_mul_lt_mul_right
      ((mul_lt_mul_of_pos_right hL_gt hnpos).trans_le hle) hnpos.le
  have hlead_ge_half : (n : ℝ) / 2 ≤ leadProcess n t₁ (X n) (t3Step γ a b n t₁ (X n) ω) ω := by
    have : 1 / 2 * (n : ℝ) < lowerFracL f c γ a b C n (X n) ω * (n : ℝ) :=
      mul_lt_mul_of_pos_right (by rwa [lowerFracL_def]) hnpos
    linarith [show lowerFracL f c γ a b C n (X n) ω * (n : ℝ) ≤
      leadProcess n t₁ (X n) (t3Step γ a b n t₁ (X n) ω) ω from hL_le]
  refine ⟨hs₃_pos, ?_, ⟨by rwa [lowerFracL_def], hL_lt1⟩, ⟨hU_gt_half, by rwa [upperFracU_def]⟩,
    hL_le, hU_ge, majorityCount_add_eq_leadProcess_of_half_le n t₁ _ (X n) hlead_ge_half, hunabs⟩
  rw [t2RoundInt_def, t3Step_def, t2Step_def]
  have hfl := hdet_t2.2.1
  omega

end Papers.arxiv_2605_19131


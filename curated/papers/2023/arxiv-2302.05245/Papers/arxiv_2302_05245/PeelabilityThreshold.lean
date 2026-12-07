module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peelability Thresholds, Fixed-Point Convergence, and Multinomial-to-Poisson Limits

This module defines the peelability threshold `c_{(k₁, k₂; α)}` for mixed hypergraphs
`k = (k₁, k₂; α)` (Dietzfelbinger et al. 2010; Rink 2013) and its uniform specialization
`λ_k = c_{(k, k; 1)}` (Molloy 2005), proves that the peeling survival fixed-point iteration
`q_{r+1} = 1 - exp(-λ (α k₁ q_r^(k₁-1) + (1 - α) k₂ q_r^(k₂-1)))` converges to `0` whenever
`λ < c_{(k₁, k₂; α)}`, evaluates `λ₂ = 1 / 2`, and establishes quantitative Poisson-series
truncation and multinomial-to-Poisson approximation bounds used in local peeling analysis.

## Main definitions

- `Papers.arxiv_2302_05245.peelingMap`: peeling fixed-point map `f_λ(x)`.
- `Papers.arxiv_2302_05245.peelabilityRatioFn`: ratio `-log(1 - x) / (α k₁ x^(k₁-1) + ...)`.
- `Papers.arxiv_2302_05245.peelabilityThreshold`: infimum `c_{(k₁, k₂; α)}` on `(0, 1)`.
- `Papers.arxiv_2302_05245.uniformPeelabilityThreshold`: `λ_k = peelabilityThreshold k k 1`.
- `Papers.arxiv_2302_05245.peelingSeq`: iterated survival probabilities `q_r`.
- `Papers.arxiv_2302_05245.poissonWeight`: Poisson probability mass `exp(-μ) μ^d / d!`.

## Main results

- `Papers.arxiv_2302_05245.peelabilityThreshold_pos`: `0 < peelabilityThreshold k₁ k₂ α`
  for `k₁, k₂ ≥ 2` and `α ∈ [0, 1]`.
- `Papers.arxiv_2302_05245.uniformPeelabilityThreshold_two`: `λ₂ = 1 / 2` (`main.tex:186`).
- `Papers.arxiv_2302_05245.tendsto_peelingSeq_zero`: `q_r → 0` for `0 ≤ λ < c_{(k₁, k₂; α)}`.
- `Papers.arxiv_2302_05245.exists_truncated_poisson_prod_close`: quantitative finite-box
  truncation of the two-type Poisson fixed-point sum.
- `Papers.arxiv_2302_05245.exists_multinomial_close_poisson`: uniform quantitative convergence
  of exact clean-hit multinomial weights to product Poisson weights.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset Filter Topology
open scoped BigOperators Nat

section Thresholds

/-- Peeling fixed-point map for mixed hypergraphs `k = (k₁, k₂; α)` at load `lam`:
`f_λ(x) = 1 - exp(-λ (α k₁ x^(k₁-1) + (1 - α) k₂ x^(k₂-1)))`. -/
noncomputable def peelingMap (k₁ k₂ : ℕ) (α lam x : ℝ) : ℝ :=
  1 - Real.exp (-(lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1))))

/-- Ratio function whose infimum on `(0, 1)` defines the peelability threshold
`c_{(k₁, k₂; α)}` (Dietzfelbinger et al. 2010; Rink 2013; `main.tex:184, 222`). -/
noncomputable def peelabilityRatioFn (k₁ k₂ : ℕ) (α x : ℝ) : ℝ :=
  -Real.log (1 - x) / (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1))

/-- Peelability threshold `c_{(k₁, k₂; α)}` for mixed hypergraphs with cardinalities `(k₁, k₂)`
and mixing fraction `α`. -/
noncomputable def peelabilityThreshold (k₁ k₂ : ℕ) (α : ℝ) : ℝ :=
  sInf (peelabilityRatioFn k₁ k₂ α '' Set.Ioo (0 : ℝ) 1)

/-- Peelability threshold `λ_k` for `k`-uniform random hypergraphs (Molloy 2005; `main.tex:184`). -/
noncomputable def uniformPeelabilityThreshold (k : ℕ) : ℝ :=
  peelabilityThreshold k k 1

theorem uniformPeelabilityThreshold_eq (k : ℕ) :
    uniformPeelabilityThreshold k = peelabilityThreshold k k 1 := by rfl

/-- Recursive peeling survival sequence `q₀ = 1`, `q_{r+1} = peelingMap k₁ k₂ α lam (q_r)`. -/
noncomputable def peelingSeq (k₁ k₂ : ℕ) (α lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => peelingMap k₁ k₂ α lam (peelingSeq k₁ k₂ α lam r)

@[simp] theorem peelingSeq_zero (k₁ k₂ : ℕ) (α lam : ℝ) :
    peelingSeq k₁ k₂ α lam 0 = 1 := by rfl

theorem peelingSeq_succ (k₁ k₂ : ℕ) (α lam : ℝ) (r : ℕ) :
    peelingSeq k₁ k₂ α lam (r + 1) = peelingMap k₁ k₂ α lam (peelingSeq k₁ k₂ α lam r) := by rfl

theorem peelingMap_eq (k₁ k₂ : ℕ) (α lam x : ℝ) :
    peelingMap k₁ k₂ α lam x =
      1 - Real.exp
        (-(lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)))) := by rfl

private lemma denom_pos {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {α x : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 < x) :
    0 < α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1) := by
  have hk₁R : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₂R : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 0 < x ^ (k₁ - 1) := pow_pos hx _
  have hx2 : 0 < x ^ (k₂ - 1) := pow_pos hx _
  by_cases hα : 0 < α
  · have t1 : 0 < α * (k₁ : ℝ) * x ^ (k₁ - 1) := mul_pos (mul_pos hα hk₁R) hx1
    have hsub : 0 ≤ 1 - α := by linarith
    have t2 : 0 ≤ (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1) := by positivity
    linarith
  · have hαeq : α = 0 := le_antisymm (not_lt.mp hα) hα0
    rw [hαeq]
    have t2 : 0 < (1 - 0) * (k₂ : ℝ) * x ^ (k₂ - 1) := by
      simpa using mul_pos hk₂R hx2
    linarith

/-- Lower bound `1 / max k₁ k₂ ≤ c_{(k₁, k₂; α)}` for all `k₁, k₂ ≥ 2` and `α ∈ [0, 1]`. -/
theorem inv_max_le_peelabilityThreshold {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 / ((max k₁ k₂ : ℕ) : ℝ) ≤ peelabilityThreshold k₁ k₂ α := by
  unfold peelabilityThreshold
  have hne : (peelabilityRatioFn k₁ k₂ α '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨peelabilityRatioFn k₁ k₂ α (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine le_csInf hne ?_
  rintro y ⟨x, ⟨hx0, hx1⟩, rfl⟩
  unfold peelabilityRatioFn
  have hden_pos : 0 < α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1) :=
    denom_pos hk₁ hk₂ hα0 hα1 hx0
  have hlog : x ≤ -Real.log (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  have hpow1 : x ^ (k₁ - 1) ≤ x := by
    have h : x ^ (k₁ - 1) ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
    simpa using h
  have hpow2 : x ^ (k₂ - 1) ≤ x := by
    have h : x ^ (k₂ - 1) ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
    simpa using h
  have hm1 : (k₁ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left k₁ k₂)
  have hm2 : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right k₁ k₂)
  have hden_le : α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1) ≤
      ((max k₁ k₂ : ℕ) : ℝ) * x := by
    have h1 : α * (k₁ : ℝ) * x ^ (k₁ - 1) ≤ α * ((max k₁ k₂ : ℕ) : ℝ) * x := by
      have ha : 0 ≤ α * (k₁ : ℝ) := by positivity
      calc α * (k₁ : ℝ) * x ^ (k₁ - 1)
          ≤ α * (k₁ : ℝ) * x := mul_le_mul_of_nonneg_left hpow1 ha
        _ ≤ α * ((max k₁ k₂ : ℕ) : ℝ) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hα0) hx0.le
    have h2 : (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1) ≤ (1 - α) * ((max k₁ k₂ : ℕ) : ℝ) * x := by
      have hsub : 0 ≤ 1 - α := by linarith
      have hb : 0 ≤ (1 - α) * (k₂ : ℝ) := by positivity
      calc (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)
          ≤ (1 - α) * (k₂ : ℝ) * x := mul_le_mul_of_nonneg_left hpow2 hb
        _ ≤ (1 - α) * ((max k₁ k₂ : ℕ) : ℝ) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hsub) hx0.le
    linarith
  have hmax_pos : (0 : ℝ) < ((max k₁ k₂ : ℕ) : ℝ) := by
    have h2 : 2 ≤ max k₁ k₂ := le_trans hk₁ (le_max_left _ _)
    exact Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hmax_pos hden_pos]
  nlinarith

/-- Strict positivity of the mixed peelability threshold for `k₁, k₂ ≥ 2` and `α ∈ [0, 1]`. -/
theorem peelabilityThreshold_pos {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < peelabilityThreshold k₁ k₂ α := by
  have hmax_pos : (0 : ℝ) < ((max k₁ k₂ : ℕ) : ℝ) := by
    have h2 : 2 ≤ max k₁ k₂ := le_trans hk₁ (le_max_left _ _)
    exact Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (div_pos one_pos hmax_pos) (inv_max_le_peelabilityThreshold hk₁ hk₂ hα0 hα1)

/-- Strict positivity of the uniform peelability threshold `λ_k` for `k ≥ 2`. -/
theorem uniformPeelabilityThreshold_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < uniformPeelabilityThreshold k :=
  peelabilityThreshold_pos hk hk (by norm_num) (by norm_num)

/-- Exact value of the 2-uniform peelability threshold: `λ₂ = 1 / 2` (`main.tex:186`). -/
theorem uniformPeelabilityThreshold_two :
    uniformPeelabilityThreshold 2 = 1 / 2 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let x : ℝ := min (1 / 2) (ε / (1 + 2 * ε))
    have hx0 : 0 < x := lt_min (by norm_num) (div_pos hε (by positivity))
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbdd : BddBelow (peelabilityRatioFn 2 2 1 '' Set.Ioo (0 : ℝ) 1) :=
      ⟨0, by
        rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
        unfold peelabilityRatioFn
        have hlog : 0 ≤ -Real.log (1 - t) := by
          have hl := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
          linarith
        have hden : 0 ≤ (1 : ℝ) * ((2 : ℕ) : ℝ) * t ^ (2 - 1) +
            (1 - 1) * ((2 : ℕ) : ℝ) * t ^ (2 - 1) := by norm_num; linarith
        exact div_nonneg hlog hden⟩
    have hcs : uniformPeelabilityThreshold 2 ≤ peelabilityRatioFn 2 2 1 x :=
      csInf_le hbdd ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hlog_upper : -Real.log (1 - x) ≤ x / (1 - x) := by
      have hl := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
      have hne : 1 - x ≠ 0 := by linarith
      have hrew : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by
        field_simp [hne]
        ring
      linarith
    have hratio : peelabilityRatioFn 2 2 1 x ≤ 1 / (2 * (1 - x)) := by
      unfold peelabilityRatioFn
      have hden : (1 : ℝ) * ((2 : ℕ) : ℝ) * x ^ (2 - 1) +
          (1 - 1) * ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by
        norm_num
      rw [hden]
      have h1x : 0 < 1 - x := by linarith
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul := (le_div_iff₀ h1x).mp hlog_upper
      nlinarith
    have hclose : 1 / (2 * (1 - x)) ≤ 1 / 2 + ε := by
      have h1x : 0 < 1 - x := by linarith
      have hxle : x ≤ ε / (1 + 2 * ε) := min_le_right _ _
      have hmul : x * (1 + 2 * ε) ≤ ε := (le_div_iff₀ (by positivity)).mp hxle
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hcs.trans (hratio.trans hclose)
  · have h := inv_max_le_peelabilityThreshold (k₁ := 2) (k₂ := 2) (α := 1) le_rfl le_rfl
      (by norm_num) (by norm_num)
    simpa [uniformPeelabilityThreshold] using h

theorem peelingMap_nonneg {k₁ k₂ : ℕ} {α lam x : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ peelingMap k₁ k₂ α lam x := by
  unfold peelingMap
  have harg : 0 ≤ lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)) := by
    have h1 : 0 ≤ 1 - α := by linarith
    positivity
  have hexp : Real.exp
      (-(lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)))) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr harg)
  linarith

theorem peelingMap_lt_one (k₁ k₂ : ℕ) (α lam x : ℝ) :
    peelingMap k₁ k₂ α lam x < 1 := by
  unfold peelingMap
  linarith [Real.exp_pos
    (-(lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1))))]

theorem peelingMap_zero {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (α lam : ℝ) :
    peelingMap k₁ k₂ α lam 0 = 0 := by
  unfold peelingMap
  have h1 : k₁ - 1 ≠ 0 := by omega
  have h2 : k₂ - 1 ≠ 0 := by omega
  simp [zero_pow h1, zero_pow h2]

theorem peelingMap_mono {k₁ k₂ : ℕ} {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    peelingMap k₁ k₂ α lam x ≤ peelingMap k₁ k₂ α lam y := by
  unfold peelingMap
  have h1 : x ^ (k₁ - 1) ≤ y ^ (k₁ - 1) := pow_le_pow_left₀ hx hxy _
  have h2 : x ^ (k₂ - 1) ≤ y ^ (k₂ - 1) := pow_le_pow_left₀ hx hxy _
  have hsub : 0 ≤ 1 - α := by linarith
  have harg : lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)) ≤
      lam * (α * (k₁ : ℝ) * y ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * y ^ (k₂ - 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hlam
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hexp := Real.exp_le_exp.mpr (neg_le_neg harg)
  linarith

theorem continuous_peelingMap (k₁ k₂ : ℕ) (α lam : ℝ) :
    Continuous (peelingMap k₁ k₂ α lam) := by
  unfold peelingMap
  fun_prop

/-- Below the peelability threshold (`λ < c_{(k₁, k₂; α)}`), the peeling fixed-point map satisfies
`f_λ(x) < x` for every `x ∈ (0, 1]`. -/
theorem peelingMap_lt_self {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {α lam x : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam_lt : lam < peelabilityThreshold k₁ k₂ α)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    peelingMap k₁ k₂ α lam x < x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · exact peelingMap_lt_one k₁ k₂ α lam 1
  · have hbdd : BddBelow (peelabilityRatioFn k₁ k₂ α '' Set.Ioo (0 : ℝ) 1) :=
      ⟨0, by
        rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
        unfold peelabilityRatioFn
        have hden := denom_pos hk₁ hk₂ hα0 hα1 ht0
        have hlog : 0 ≤ -Real.log (1 - t) := by
          have hl := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
          linarith
        exact div_nonneg hlog hden.le⟩
    have hlt_ratio : lam < peelabilityRatioFn k₁ k₂ α x :=
      lt_of_lt_of_le hlam_lt (csInf_le hbdd ⟨x, ⟨hx0, hxlt⟩, rfl⟩)
    unfold peelabilityRatioFn at hlt_ratio
    have hden := denom_pos hk₁ hk₂ hα0 hα1 hx0
    have hmul : lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1)) <
        -Real.log (1 - x) := (lt_div_iff₀ hden).mp hlt_ratio
    have hneg : Real.log (1 - x) <
        -(lam * (α * (k₁ : ℝ) * x ^ (k₁ - 1) + (1 - α) * (k₂ : ℝ) * x ^ (k₂ - 1))) := by linarith
    have hexp := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_log (show 0 < 1 - x by linarith)] at hexp
    unfold peelingMap
    linarith

theorem peelingSeq_mem_Icc {k₁ k₂ : ℕ} {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (r : ℕ) :
    0 ≤ peelingSeq k₁ k₂ α lam r ∧ peelingSeq k₁ k₂ α lam r ≤ 1 := by
  induction r with
  | zero => simp [peelingSeq_zero]
  | succ r ih =>
    rw [peelingSeq_succ]
    exact ⟨peelingMap_nonneg hα0 hα1 hlam ih.1, (peelingMap_lt_one k₁ k₂ α lam _).le⟩

theorem peelingSeq_antitone {k₁ k₂ : ℕ} {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) :
    Antitone (peelingSeq k₁ k₂ α lam) := by
  refine antitone_nat_of_succ_le fun r => ?_
  induction r with
  | zero =>
    rw [peelingSeq_succ, peelingSeq_zero]
    exact (peelingMap_lt_one k₁ k₂ α lam 1).le
  | succ r ih =>
    rw [peelingSeq_succ, peelingSeq_succ]
    exact peelingMap_mono hα0 hα1 hlam (peelingSeq_mem_Icc hα0 hα1 hlam (r + 1)).1 ih

/-- **Subcritical fixed-point convergence**: below the mixed peelability threshold
(`0 ≤ λ < c_{(k₁, k₂; α)}`), the iterated peeling survival probabilities `q_r` converge to `0`. -/
theorem tendsto_peelingSeq_zero {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {α lam : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam) (hlam_lt : lam < peelabilityThreshold k₁ k₂ α) :
    Tendsto (peelingSeq k₁ k₂ α lam) atTop (𝓝 0) := by
  have hanti := peelingSeq_antitone (k₁ := k₁) (k₂ := k₂) hα0 hα1 hlam0
  have hbdd : BddBelow (Set.range (peelingSeq k₁ k₂ α lam)) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact (peelingSeq_mem_Icc hα0 hα1 hlam0 r).1⟩
  have htend : Tendsto (peelingSeq k₁ k₂ α lam) atTop (𝓝 (⨅ r, peelingSeq k₁ k₂ α lam r)) :=
    tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ r, peelingSeq k₁ k₂ α lam r
  have hL0 : 0 ≤ L := le_ciInf fun r => (peelingSeq_mem_Icc hα0 hα1 hlam0 r).1
  have hL1 : L ≤ 1 := ciInf_le hbdd 0 |>.trans (by simp [peelingSeq_zero])
  have hshift : Tendsto (fun r => peelingSeq k₁ k₂ α lam (r + 1)) atTop (𝓝 L) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hmap : Tendsto (fun r => peelingMap k₁ k₂ α lam (peelingSeq k₁ k₂ α lam r)) atTop
      (𝓝 (peelingMap k₁ k₂ α lam L)) :=
    ((continuous_peelingMap k₁ k₂ α lam).tendsto L).comp htend
  have hfix : peelingMap k₁ k₂ α lam L = L :=
    tendsto_nhds_unique hmap hshift
  have hL_zero : L = 0 := by
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    have hlt := peelingMap_lt_self hk₁ hk₂ hα0 hα1 hlam_lt hpos hL1
    linarith
  rwa [← hL_zero]

end Thresholds

section PoissonLimits

/-- Poisson probability weight `exp(-μ) * μ^d / d!`. -/
noncomputable def poissonWeight (μ : ℝ) (d : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ d / (d ! : ℝ)

theorem poissonWeight_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (d : ℕ) :
    0 ≤ poissonWeight μ d := by
  unfold poissonWeight
  positivity

theorem hasSum_poissonWeight_mul_pow (μ r : ℝ) :
    HasSum (fun d : ℕ => poissonWeight μ d * r ^ d) (Real.exp (μ * (r - 1))) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (μ * r)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have hmul := hexp.mul_left (Real.exp (-μ))
  have hrhs : Real.exp (-μ) * Real.exp (μ * r) = Real.exp (μ * (r - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun d => ?_
  unfold poissonWeight
  rw [mul_pow]
  ring

theorem hasSum_poissonWeight (μ : ℝ) :
    HasSum (poissonWeight μ) 1 := by
  simpa using hasSum_poissonWeight_mul_pow μ 1

theorem sum_poissonWeight_le_one {μ : ℝ} (hμ : 0 ≤ μ) (B : ℕ) :
    ∑ d ∈ Finset.range B, poissonWeight μ d ≤ 1 := by
  have h := hasSum_poissonWeight μ
  have hle := h.summable.sum_le_tsum (Finset.range B) (fun d _ => poissonWeight_nonneg hμ d)
  rwa [h.tsum_eq] at hle

/-- Exponential 1-Lipschitz bound on `(-∞, 0]`: `|exp a - exp b| ≤ |a - b|` for `a, b ≤ 0`. -/
theorem abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hab)]
  have hb1 : Real.exp b ≤ 1 := by simpa using Real.exp_le_exp.mpr hb
  have h1 : 1 + (a - b) ≤ Real.exp (a - b) := by linarith [Real.add_one_le_exp (a - b)]
  have hmul : Real.exp b * (1 + (a - b)) ≤ Real.exp b * Real.exp (a - b) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
  have hrew : Real.exp b * Real.exp (a - b) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hrew] at hmul
  nlinarith

/-- Two-sided exponential sandwich for `(1 - s / n) ^ M` when `s < n`. -/
theorem one_sub_div_pow_bounds {s n M : ℕ} (hsn : s < n) :
    Real.exp (-((M : ℝ) * (s : ℝ) / ((n : ℝ) - (s : ℝ)))) ≤
      (1 - (s : ℝ) / (n : ℝ)) ^ M ∧
    (1 - (s : ℝ) / (n : ℝ)) ^ M ≤
      Real.exp (-((M : ℝ) * (s : ℝ) / (n : ℝ))) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hns : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hsn
    linarith
  have hbase : 0 < 1 - (s : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn]
    exact Nat.cast_lt.mpr hsn
  have hlog_ub : Real.log (1 - (s : ℝ) / (n : ℝ)) ≤ -((s : ℝ) / (n : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos hbase
    linarith
  have hlog_lb : -((s : ℝ) / ((n : ℝ) - (s : ℝ))) ≤ Real.log (1 - (s : ℝ) / (n : ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos hbase
    have hrew : 1 - (1 - (s : ℝ) / (n : ℝ))⁻¹ = -((s : ℝ) / ((n : ℝ) - (s : ℝ))) := by
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
      have hns0 : (n : ℝ) - (s : ℝ) ≠ 0 := ne_of_gt hns
      field_simp [hn0, hns0]
      ring
    linarith
  have hpow_eq : (1 - (s : ℝ) / (n : ℝ)) ^ M =
      Real.exp ((M : ℝ) * Real.log (1 - (s : ℝ) / (n : ℝ))) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hbase M)]
  rw [hpow_eq]
  constructor
  · apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg M)
    have hrew : (M : ℝ) * -((s : ℝ) / ((n : ℝ) - (s : ℝ))) =
        -((M : ℝ) * (s : ℝ) / ((n : ℝ) - (s : ℝ))) := by ring
    linarith
  · apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlog_ub (Nat.cast_nonneg M)
    have hrew : (M : ℝ) * -((s : ℝ) / (n : ℝ)) = -((M : ℝ) * (s : ℝ) / (n : ℝ)) := by ring
    linarith

/-- Truncated two-type Poisson fixed-point sum factors across `s` independent coordinates and
approximates `(1 - exp(-(μ₁ q₁ + μ₂ q₂))) ^ s` arbitrarily closely as the box cap `B` grows. -/
theorem exists_truncated_poisson_prod_close (μ₁ μ₂ q₁ q₂ : ℝ)
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧
      |(∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
          (∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val *
            (1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val))) -
        (1 - Real.exp (-(μ₁ * q₁ + μ₂ * q₂))) ^ s| ≤ ε ∧
      1 - (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
          ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val) ≤ ε := by
  let S₁ : ℕ → ℝ := fun B => ∑ a ∈ Finset.range B, poissonWeight μ₁ a
  let S₂ : ℕ → ℝ := fun B => ∑ b ∈ Finset.range B, poissonWeight μ₂ b
  let T₁ : ℕ → ℝ := fun B => ∑ a ∈ Finset.range B, poissonWeight μ₁ a * (1 - q₁) ^ a
  let T₂ : ℕ → ℝ := fun B => ∑ b ∈ Finset.range B, poissonWeight μ₂ b * (1 - q₂) ^ b
  have hS₁ : Tendsto S₁ atTop (𝓝 1) := (hasSum_poissonWeight μ₁).tendsto_sum_nat
  have hS₂ : Tendsto S₂ atTop (𝓝 1) := (hasSum_poissonWeight μ₂).tendsto_sum_nat
  have hT₁ : Tendsto T₁ atTop (𝓝 (Real.exp (-(μ₁ * q₁)))) := by
    have h := (hasSum_poissonWeight_mul_pow μ₁ (1 - q₁)).tendsto_sum_nat
    have heq : μ₁ * (1 - q₁ - 1) = -(μ₁ * q₁) := by ring
    rwa [heq] at h
  have hT₂ : Tendsto T₂ atTop (𝓝 (Real.exp (-(μ₂ * q₂)))) := by
    have h := (hasSum_poissonWeight_mul_pow μ₂ (1 - q₂)).tendsto_sum_nat
    have heq : μ₂ * (1 - q₂ - 1) = -(μ₂ * q₂) := by ring
    rwa [heq] at h
  have hmain : Tendsto (fun B => (S₁ B * S₂ B - T₁ B * T₂ B) ^ s) atTop
      (𝓝 ((1 - Real.exp (-(μ₁ * q₁ + μ₂ * q₂))) ^ s)) := by
    have hprod := ((hS₁.mul hS₂).sub (hT₁.mul hT₂)).pow s
    have hlim : (1 * 1 - Real.exp (-(μ₁ * q₁)) * Real.exp (-(μ₂ * q₂))) ^ s =
        (1 - Real.exp (-(μ₁ * q₁ + μ₂ * q₂))) ^ s := by
      rw [one_mul, ← Real.exp_add]
      congr 3
      ring
    rwa [hlim] at hprod
  have hmass : Tendsto (fun B => 1 - (S₁ B * S₂ B) ^ s) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hS₁.mul hS₂).pow s)
    simpa using h
  rcases Metric.tendsto_atTop.mp hmain ε hε with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hmass ε hε with ⟨N₂, hN₂⟩
  let B : ℕ := max (max N₁ N₂) 1
  have hBpos : 0 < B := by omega
  have h1 : |(S₁ B * S₂ B - T₁ B * T₂ B) ^ s -
      (1 - Real.exp (-(μ₁ * q₁ + μ₂ * q₂))) ^ s| ≤ ε := by
    have h := hN₁ B (le_trans (le_max_left _ _) (le_max_left _ _))
    exact (Real.dist_eq _ _ ▸ h).le
  have h2 : 1 - (S₁ B * S₂ B) ^ s ≤ ε := by
    have h := hN₂ B (le_trans (le_max_right _ _) (le_max_left _ _))
    have habs : |1 - (S₁ B * S₂ B) ^ s| < ε := by simpa [Real.dist_eq] using h
    exact (le_abs_self _).trans habs.le
  refine ⟨B, hBpos, ?_, ?_⟩
  · have hfactor :
        (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
          ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val *
            (1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val)) =
        (S₁ B * S₂ B - T₁ B * T₂ B) ^ s := by
      have hpair :
          (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val *
              (1 - (1 - q₁) ^ (d₁ i).val * (1 - q₂) ^ (d₂ i).val)) =
          ∑ p : Fin s → Fin B × Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (p i).1.val * poissonWeight μ₂ (p i).2.val *
              (1 - (1 - q₁) ^ (p i).1.val * (1 - q₂) ^ (p i).2.val) := by
        rw [← Fintype.sum_prod_type']
        let e : ((Fin s → Fin B) × (Fin s → Fin B)) ≃ (Fin s → Fin B × Fin B) :=
          (Equiv.arrowProdEquivProdArrow _ _ _).symm
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hps :
          (∏ _i : Fin s, ∑ ab : Fin B × Fin B,
            poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val *
              (1 - (1 - q₁) ^ ab.1.val * (1 - q₂) ^ ab.2.val)) =
          ∑ p : Fin s → Fin B × Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (p i).1.val * poissonWeight μ₂ (p i).2.val *
              (1 - (1 - q₁) ^ (p i).1.val * (1 - q₂) ^ (p i).2.val) :=
        Fintype.prod_sum fun (_ : Fin s) (ab : Fin B × Fin B) =>
          poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val *
            (1 - (1 - q₁) ^ ab.1.val * (1 - q₂) ^ ab.2.val)
      rw [hpair, ← hps]
      have hcoord : ∀ _i : Fin s,
          (∑ ab : Fin B × Fin B, poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val *
            (1 - (1 - q₁) ^ ab.1.val * (1 - q₂) ^ ab.2.val)) =
          S₁ B * S₂ B - T₁ B * T₂ B := by
        intro _
        rw [Fintype.sum_prod_type]
        have hsplit : ∀ a b : Fin B,
            poissonWeight μ₁ a.val * poissonWeight μ₂ b.val *
              (1 - (1 - q₁) ^ a.val * (1 - q₂) ^ b.val) =
            poissonWeight μ₁ a.val * poissonWeight μ₂ b.val -
              (poissonWeight μ₁ a.val * (1 - q₁) ^ a.val) *
                (poissonWeight μ₂ b.val * (1 - q₂) ^ b.val) := fun _ _ => by ring
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [S₁, S₂, T₁, T₂]
        rw [Fin.sum_univ_eq_sum_range (poissonWeight μ₁),
          Fin.sum_univ_eq_sum_range (poissonWeight μ₂),
          Fin.sum_univ_eq_sum_range (fun a => poissonWeight μ₁ a * (1 - q₁) ^ a),
          Fin.sum_univ_eq_sum_range (fun b => poissonWeight μ₂ b * (1 - q₂) ^ b)]
      rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rwa [hfactor]
  · have hfactor2 :
        (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
          ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val) =
        (S₁ B * S₂ B) ^ s := by
      have hpair :
          (∑ d₁ : Fin s → Fin B, ∑ d₂ : Fin s → Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (d₁ i).val * poissonWeight μ₂ (d₂ i).val) =
          ∑ p : Fin s → Fin B × Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (p i).1.val * poissonWeight μ₂ (p i).2.val := by
        rw [← Fintype.sum_prod_type']
        let e : ((Fin s → Fin B) × (Fin s → Fin B)) ≃ (Fin s → Fin B × Fin B) :=
          (Equiv.arrowProdEquivProdArrow _ _ _).symm
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      have hps :
          (∏ _i : Fin s, ∑ ab : Fin B × Fin B,
            poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val) =
          ∑ p : Fin s → Fin B × Fin B,
            ∏ i : Fin s, poissonWeight μ₁ (p i).1.val * poissonWeight μ₂ (p i).2.val :=
        Fintype.prod_sum fun (_ : Fin s) (ab : Fin B × Fin B) =>
          poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val
      rw [hpair, ← hps]
      have hcoord : ∀ _i : Fin s,
          (∑ ab : Fin B × Fin B, poissonWeight μ₁ ab.1.val * poissonWeight μ₂ ab.2.val) =
          S₁ B * S₂ B := by
        intro _
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [S₁, S₂]
        rw [Fin.sum_univ_eq_sum_range (poissonWeight μ₁),
          Fin.sum_univ_eq_sum_range (poissonWeight μ₂)]
      rw [Finset.prod_congr rfl fun i _ => hcoord i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rwa [hfactor2]

/-- Exact clean-hit multinomial weight formula for `m` edges of arity `k` hitting `s` target
vertices with degree vector `d : Fin s → Fin B` on `n` total vertices. -/
@[expose] noncomputable def multinomialWeight (s k n m : ℕ) {B : ℕ} (d : Fin s → Fin B) : ℝ :=
  let D : ℕ := ∑ i : Fin s, (d i).val
  (Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D *
    (∏ i : Fin s, (k : ℝ) ^ (d i).val / ((d i).val ! : ℝ)) *
    (1 - (s : ℝ) / (n : ℝ)) ^ (k * m - D)

theorem multinomialWeight_eq (s k n m : ℕ) {B : ℕ} (d : Fin s → Fin B) :
    multinomialWeight s k n m d =
      (Nat.descFactorial m (∑ i : Fin s, (d i).val) : ℝ) /
        (n : ℝ) ^ (∑ i : Fin s, (d i).val) *
        (∏ i : Fin s, (k : ℝ) ^ (d i).val / ((d i).val ! : ℝ)) *
        (1 - (s : ℝ) / (n : ℝ)) ^ (k * m - ∑ i : Fin s, (d i).val) := by rfl

private lemma descFactorial_div_pow_close {D : ℕ} {c : ℝ} (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ n ≥ n₀, ∀ m : ℕ, |(m : ℝ) / (n : ℝ) - c| ≤ δ →
        |(Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D - c ^ D| ≤ ε := by
  induction D generalizing ε with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, fun n _ m _ => ?_⟩
    simp [hε.le]
  | succ D ih =>
    let C : ℝ := max 1 (c + 1)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hCc : c + 1 ≤ C := le_max_right _ _
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC1
    have hε1 : 0 < ε / (2 * C) := div_pos hε (by positivity)
    have hε2 : 0 < ε / (2 * C ^ D) := div_pos hε (by positivity)
    rcases ih hε1 with ⟨δ₁, hδ₁, n₁, hn₁, hih⟩
    let δ : ℝ := min (min δ₁ 1) (ε / (4 * C ^ D))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ one_pos) (div_pos hε (by positivity))
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((D : ℝ) / (ε / (4 * C ^ D)))
    let n₀ : ℕ := max (max n₁ 1) n₂
    refine ⟨δ, hδ_pos, n₀, by omega, fun n hn m hm => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : |(m : ℝ) / (n : ℝ) - c| ≤ δ₁ :=
      hm.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hm_le1 : |(m : ℝ) / (n : ℝ) - c| ≤ 1 :=
      hm.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hm_eps : |(m : ℝ) / (n : ℝ) - c| ≤ ε / (4 * C ^ D) := hm.trans (min_le_right _ _)
    have hprev := hih n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) m hm1
    have hD_over_n : (D : ℝ) / (n : ℝ) ≤ ε / (4 * C ^ D) := by
      have hn_gt : (D : ℝ) / (ε / (4 * C ^ D)) < (n : ℝ) :=
        lt_of_lt_of_le hn₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have hpos_e : 0 < ε / (4 * C ^ D) := div_pos hε (by positivity)
      rw [div_le_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hpos_e).mp hn_gt
      linarith
    have hlast_bound : |((m - D : ℕ) : ℝ) / (n : ℝ) - c| ≤ ε / (2 * C ^ D) := by
      have h24 : ε / (4 * C ^ D) + ε / (4 * C ^ D) = ε / (2 * C ^ D) := by
        field_simp [ne_of_gt (pow_pos hC_pos D)]
        ring
      by_cases hDm : D ≤ m
      · rw [Nat.cast_sub hDm, sub_div]
        have htri : |((m : ℝ) / (n : ℝ) - (D : ℝ) / (n : ℝ)) - c| ≤
            |(m : ℝ) / (n : ℝ) - c| + |(D : ℝ) / (n : ℝ)| := by
          have hrew : ((m : ℝ) / (n : ℝ) - (D : ℝ) / (n : ℝ)) - c =
              ((m : ℝ) / (n : ℝ) - c) - (D : ℝ) / (n : ℝ) := by ring
          rw [hrew]
          exact abs_sub _ _
        rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg D) hn_pos.le)] at htri
        linarith
      · have hsub0 : m - D = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hDm)
        rw [hsub0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hc]
        have hm_lt : (m : ℝ) / (n : ℝ) ≤ (D : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hDm)) hn_pos.le
        have hc_le : c ≤ (m : ℝ) / (n : ℝ) + ε / (4 * C ^ D) := by
          linarith [(abs_le.mp hm_eps).1]
        linarith
    have hlast_C : ((m - D : ℕ) : ℝ) / (n : ℝ) ≤ C := by
      have h1 : ((m - D : ℕ) : ℝ) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m D)) hn_pos.le
      have h2 : (m : ℝ) / (n : ℝ) ≤ c + 1 := by linarith [(abs_le.mp hm_le1).2]
      linarith
    have hprev_nonneg : 0 ≤ ((m - D : ℕ) : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hsplit : (Nat.descFactorial m (D + 1) : ℝ) / (n : ℝ) ^ (D + 1) =
        ((Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D) * (((m - D : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [hsplit, pow_succ]
    have hrew : ((Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D) * (((m - D : ℕ) : ℝ) / (n : ℝ)) -
        c ^ D * c =
        ((Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D - c ^ D) * (((m - D : ℕ) : ℝ) / (n : ℝ)) +
          c ^ D * (((m - D : ℕ) : ℝ) / (n : ℝ) - c) := by ring
    rw [hrew]
    have htri := abs_add_le
      (((Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D - c ^ D) * (((m - D : ℕ) : ℝ) / (n : ℝ)))
      (c ^ D * (((m - D : ℕ) : ℝ) / (n : ℝ) - c))
    rw [abs_mul, abs_mul, abs_of_nonneg hprev_nonneg, abs_of_nonneg (pow_nonneg hc D)] at htri
    have hterm1 : |(Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D - c ^ D| *
        (((m - D : ℕ) : ℝ) / (n : ℝ)) ≤ ε / 2 := by
      calc |(Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D - c ^ D| * (((m - D : ℕ) : ℝ) / (n : ℝ))
          ≤ (ε / (2 * C)) * C :=
            mul_le_mul hprev hlast_C hprev_nonneg hε1.le
        _ = ε / 2 := by field_simp [ne_of_gt hC_pos]
    have hcD_le : c ^ D ≤ C ^ D := pow_le_pow_left₀ hc (by linarith) D
    have hterm2 : c ^ D * |((m - D : ℕ) : ℝ) / (n : ℝ) - c| ≤ ε / 2 := by
      calc c ^ D * |((m - D : ℕ) : ℝ) / (n : ℝ) - c|
          ≤ C ^ D * (ε / (2 * C ^ D)) :=
            mul_le_mul hcD_le hlast_bound (abs_nonneg _) (pow_nonneg hC_pos.le D)
        _ = ε / 2 := by field_simp [ne_of_gt (pow_pos hC_pos D)]
    linarith

/-- Uniform quantitative multinomial-to-Poisson convergence over the finite degree box
`d : Fin s → Fin B`. -/
theorem exists_multinomial_close_poisson (s k B : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, s < n₀ ∧
      ∀ n ≥ n₀, ∀ m : ℕ, |(m : ℝ) / (n : ℝ) - c| ≤ δ →
        ∀ d : Fin s → Fin B,
          |multinomialWeight s k n m d - ∏ i : Fin s, poissonWeight (c * (k : ℝ)) (d i).val| ≤
            ε := by
  have hsingle : ∀ d : Fin s → Fin B,
      ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, s < n₀ ∧
        ∀ n ≥ n₀, ∀ m : ℕ, |(m : ℝ) / (n : ℝ) - c| ≤ δ →
          |multinomialWeight s k n m d - ∏ i : Fin s, poissonWeight (c * (k : ℝ)) (d i).val| ≤
            ε := by
    intro d
    let D : ℕ := ∑ i : Fin s, (d i).val
    let K : ℝ := ∏ i : Fin s, (k : ℝ) ^ (d i).val / ((d i).val ! : ℝ)
    have hK_pos : 0 < K := by
      refine Finset.prod_pos fun i _ => div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hpois_eq :
        (∏ i : Fin s, poissonWeight (c * (k : ℝ)) (d i).val) =
          c ^ D * K * Real.exp (-((s : ℝ) * (c * (k : ℝ)))) := by
      have hterm : ∀ i : Fin s,
          poissonWeight (c * (k : ℝ)) (d i).val =
            Real.exp (-(c * (k : ℝ))) * c ^ (d i).val *
              ((k : ℝ) ^ (d i).val / ((d i).val ! : ℝ)) := by
        intro i
        unfold poissonWeight
        rw [mul_pow]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
        ← Finset.prod_pow_eq_pow_sum]
      have hexp_eq : (s : ℝ) * -(c * (k : ℝ)) = -((s : ℝ) * (c * (k : ℝ))) := by ring
      rw [hexp_eq]
      dsimp only [K, D]
      ring
    have hεA : 0 < ε / (2 * K) := div_pos hε (by positivity)
    rcases descFactorial_div_pow_close (D := D) hc hεA with ⟨δ₁, hδ₁, n₁, hn₁, hdesc⟩
    let M_c : ℝ := max 1 (c ^ D * K)
    have hMc_pos : 0 < M_c := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hεB : 0 < ε / (2 * M_c) := div_pos hε (by positivity)
    let δ₂ : ℝ := ε / (6 * M_c * max 1 ((s : ℝ) * (k : ℝ)))
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    let δ : ℝ := min (min δ₁ 1) δ₂
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ one_pos) hδ₂
    let R_num : ℝ := (s : ℝ) * ((k : ℝ) * (c + 1) * (s : ℝ) + (D : ℝ)) + 1
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (R_num / (ε / (6 * M_c)) + (s : ℝ))
    let n₀ : ℕ := max (max n₁ (s + 1)) (max n₂ (2 * s + 1))
    refine ⟨δ, hδ_pos, n₀, by omega, fun n hn m hm => ?_⟩
    have hsn : s < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by
      have : (s : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hsn
      linarith
    have hm1 : |(m : ℝ) / (n : ℝ) - c| ≤ δ₁ :=
      hm.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hm_le1 : |(m : ℝ) / (n : ℝ) - c| ≤ 1 :=
      hm.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hm2 : |(m : ℝ) / (n : ℝ) - c| ≤ δ₂ := hm.trans (min_le_right _ _)
    have hm_ub : (m : ℝ) / (n : ℝ) ≤ c + 1 := by linarith [(abs_le.mp hm_le1).2]
    have hdesc_b := hdesc n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) m hm1
    have hbase0 : 0 ≤ (1 - (s : ℝ) / (n : ℝ)) ^ (k * m - D) := by
      refine pow_nonneg ?_ _
      have : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hsn.le)
      linarith
    have hbase1 : (1 - (s : ℝ) / (n : ℝ)) ^ (k * m - D) ≤ 1 := by
      refine pow_le_one₀ ?_ ?_
      · have : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hsn.le)
        linarith
      · have : 0 ≤ (s : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg s) hn_pos.le
        linarith
    have hpow_close :
        |(1 - (s : ℝ) / (n : ℝ)) ^ (k * m - D) - Real.exp (-((s : ℝ) * (c * (k : ℝ))))| ≤
          ε / (2 * M_c) := by
      have hsnd := one_sub_div_pow_bounds (M := k * m - D) hsn
      set a₁ := -(((k * m - D : ℕ) : ℝ) * (s : ℝ) / ((n : ℝ) - (s : ℝ)))
      set a₂ := -(((k * m - D : ℕ) : ℝ) * (s : ℝ) / (n : ℝ))
      set a₀ := -((s : ℝ) * (c * (k : ℝ)))
      have ha₁ : a₁ ≤ 0 := by
        dsimp only [a₁]
        exact neg_nonpos.mpr (div_nonneg (by positivity) hns_pos.le)
      have ha₂ : a₂ ≤ 0 := by
        dsimp only [a₂]
        exact neg_nonpos.mpr (div_nonneg (by positivity) hn_pos.le)
      have ha₀ : a₀ ≤ 0 := by
        dsimp only [a₀]
        have : 0 ≤ (s : ℝ) * (c * (k : ℝ)) := by positivity
        linarith
      have hkmD_diff : |((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| ≤
          (D : ℝ) / (n : ℝ) := by
        by_cases hDkm : D ≤ k * m
        · rw [Nat.cast_sub hDkm, Nat.cast_mul, sub_div]
          have hrew : (k : ℝ) * (m : ℝ) / (n : ℝ) - (D : ℝ) / (n : ℝ) -
              (k : ℝ) * ((m : ℝ) / (n : ℝ)) = -((D : ℝ) / (n : ℝ)) := by ring
          rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg D) hn_pos.le)]
        · have hsub0 : k * m - D = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hDkm)
          rw [hsub0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
          have hlt : (k : ℝ) * (m : ℝ) ≤ (D : ℝ) := by
            exact_mod_cast (le_of_not_ge hDkm)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hlt hn_pos.le
      have hdiff2 : |a₂ - a₀| ≤ (s : ℝ) * (k : ℝ) * δ₂ + (s : ℝ) * (D : ℝ) / (n : ℝ) := by
        have hrew : a₂ - a₀ = -((s : ℝ) *
            ((((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))) +
              (k : ℝ) * ((m : ℝ) / (n : ℝ) - c))) := by
          dsimp only [a₂, a₀]; ring
        rw [hrew, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
        have htri : |(((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))) +
            (k : ℝ) * ((m : ℝ) / (n : ℝ) - c)| ≤
            |((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| +
              (k : ℝ) * |(m : ℝ) / (n : ℝ) - c| := by
          have h0 := abs_add_le
            (((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ)))
            ((k : ℝ) * ((m : ℝ) / (n : ℝ) - c))
          have hkabs : |(k : ℝ) * ((m : ℝ) / (n : ℝ) - c)| =
              (k : ℝ) * |(m : ℝ) / (n : ℝ) - c| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          linarith
        have h1 : (s : ℝ) * |((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| ≤
            (s : ℝ) * ((D : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hkmD_diff (Nat.cast_nonneg s)
        have h2 : (s : ℝ) * ((k : ℝ) * |(m : ℝ) / (n : ℝ) - c|) ≤ (s : ℝ) * (k : ℝ) * δ₂ := by
          have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ (s : ℝ) * (k : ℝ) by positivity)
          linarith
        have h3 : (s : ℝ) * (|((k * m - D : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) * ((m : ℝ) / (n : ℝ))| +
            (k : ℝ) * |(m : ℝ) / (n : ℝ) - c|) ≤
            (s : ℝ) * (k : ℝ) * δ₂ + (s : ℝ) * (D : ℝ) / (n : ℝ) := by
          have : (s : ℝ) * ((D : ℝ) / (n : ℝ)) = (s : ℝ) * (D : ℝ) / (n : ℝ) := by ring
          linarith
        exact (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg s)).trans h3
      have hdiff12 : |a₁ - a₂| ≤ (s : ℝ) * (k : ℝ) * (c + 1) * (s : ℝ) / ((n : ℝ) - (s : ℝ)) := by
        have hrew : a₁ - a₂ =
            -((((k * m - D : ℕ) : ℝ) / (n : ℝ)) * (s : ℝ) * (s : ℝ) / ((n : ℝ) - (s : ℝ))) := by
          dsimp only [a₁, a₂]
          field_simp [ne_of_gt hn_pos, ne_of_gt hns_pos]
          ring
        rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hns_pos.le)]
        have hkm_le : ((k * m - D : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) * (c + 1) := by
          have h1 : ((k * m - D : ℕ) : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
            have : k * m - D ≤ k * m := Nat.sub_le _ _
            exact_mod_cast this
          have h2 : ((k * m - D : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) * ((m : ℝ) / (n : ℝ)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h1 hn_pos.le
          exact h2.trans (mul_le_mul_of_nonneg_left hm_ub (Nat.cast_nonneg k))
        have hnum : ((k * m - D : ℕ) : ℝ) / (n : ℝ) * (s : ℝ) * (s : ℝ) ≤
            (s : ℝ) * (k : ℝ) * (c + 1) * (s : ℝ) := by
          have hss : 0 ≤ (s : ℝ) * (s : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right hkm_le hss
          linarith
        exact div_le_div_of_nonneg_right hnum hns_pos.le
      have hsk_δ : (s : ℝ) * (k : ℝ) * δ₂ ≤ ε / (6 * M_c) := by
        dsimp only [δ₂]
        have hmax_ge : (s : ℝ) * (k : ℝ) ≤ max 1 ((s : ℝ) * (k : ℝ)) := le_max_right _ _
        have hmax_pos : (0 : ℝ) < max 1 ((s : ℝ) * (k : ℝ)) :=
          lt_of_lt_of_le one_pos (le_max_left _ _)
        have hden_pos : 0 < 6 * M_c * max 1 ((s : ℝ) * (k : ℝ)) := by positivity
        have h1 : (s : ℝ) * (k : ℝ) * (ε / (6 * M_c * max 1 ((s : ℝ) * (k : ℝ)))) ≤
            max 1 ((s : ℝ) * (k : ℝ)) * (ε / (6 * M_c * max 1 ((s : ℝ) * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right hmax_ge (div_nonneg hε.le hden_pos.le)
        have h2 : max 1 ((s : ℝ) * (k : ℝ)) * (ε / (6 * M_c * max 1 ((s : ℝ) * (k : ℝ)))) =
            ε / (6 * M_c) := by
          field_simp [ne_of_gt hMc_pos, ne_of_gt hmax_pos]
        linarith
      have hR_bound : R_num / ((n : ℝ) - (s : ℝ)) ≤ ε / (6 * M_c) := by
        have hns_gt : R_num / (ε / (6 * M_c)) < (n : ℝ) - (s : ℝ) := by
          have hn2_le : (n₂ : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
          linarith
        have hpos6 : 0 < ε / (6 * M_c) := div_pos hε (by positivity)
        rw [div_le_iff₀ hns_pos]
        have h1 := (div_lt_iff₀ hpos6).mp hns_gt
        linarith
      have hD_term : (s : ℝ) * (D : ℝ) / (n : ℝ) ≤ R_num / ((n : ℝ) - (s : ℝ)) := by
        have hnum : (s : ℝ) * (D : ℝ) ≤ R_num := by
          dsimp only [R_num]
          have : 0 ≤ (s : ℝ) * ((k : ℝ) * (c + 1) * (s : ℝ)) := by positivity
          linarith
        have h1 : (s : ℝ) * (D : ℝ) / (n : ℝ) ≤ (s : ℝ) * (D : ℝ) / ((n : ℝ) - (s : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hns_pos (by linarith)
        exact h1.trans (div_le_div_of_nonneg_right hnum hns_pos.le)
      have hS_term : (s : ℝ) * (k : ℝ) * (c + 1) * (s : ℝ) / ((n : ℝ) - (s : ℝ)) ≤
          R_num / ((n : ℝ) - (s : ℝ)) := by
        have hnum : (s : ℝ) * (k : ℝ) * (c + 1) * (s : ℝ) ≤ R_num := by
          dsimp only [R_num]
          have : 0 ≤ (s : ℝ) * (D : ℝ) := by positivity
          linarith
        exact div_le_div_of_nonneg_right hnum hns_pos.le
      have h36 : ε / (6 * M_c) + ε / (6 * M_c) + ε / (6 * M_c) = ε / (2 * M_c) := by
        field_simp [ne_of_gt hMc_pos]
        ring
      have ha₁₀ : |a₁ - a₀| ≤ ε / (2 * M_c) := by
        have htri : |a₁ - a₀| ≤ |a₁ - a₂| + |a₂ - a₀| := by
          have : a₁ - a₀ = (a₁ - a₂) + (a₂ - a₀) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      have ha₂₀ : |a₂ - a₀| ≤ ε / (2 * M_c) := by
        have hpos6 : 0 ≤ ε / (6 * M_c) := div_nonneg hε.le (by positivity)
        linarith
      have hexp1 := (abs_exp_sub_exp_le_of_nonpos ha₁ ha₀).trans ha₁₀
      have hexp2 := (abs_exp_sub_exp_le_of_nonpos ha₂ ha₀).trans ha₂₀
      rw [abs_le] at hexp1 hexp2 ⊢
      constructor <;> linarith [hsnd.1, hsnd.2]
    unfold multinomialWeight
    dsimp only [D] at hdesc_b hpow_close hbase0 hbase1 hpois_eq ⊢
    rw [hpois_eq]
    set A := (Nat.descFactorial m D : ℝ) / (n : ℝ) ^ D
    set P := (1 - (s : ℝ) / (n : ℝ)) ^ (k * m - D)
    set E0 := Real.exp (-((s : ℝ) * (c * (k : ℝ))))
    have hrew : A * K * P - c ^ D * K * E0 =
        (A - c ^ D) * K * P + (c ^ D * K) * (P - E0) := by ring
    rw [hrew]
    have htri := abs_add_le ((A - c ^ D) * K * P) ((c ^ D * K) * (P - E0))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK_pos.le, abs_of_nonneg hbase0,
      abs_of_nonneg (mul_nonneg (pow_nonneg hc D) hK_pos.le)] at htri
    have hterm1 : |A - c ^ D| * K * P ≤ ε / 2 := by
      have h1 : |A - c ^ D| * K ≤ ε / 2 := by
        calc |A - c ^ D| * K
            ≤ (ε / (2 * K)) * K := mul_le_mul_of_nonneg_right hdesc_b hK_pos.le
          _ = ε / 2 := by field_simp [ne_of_gt hK_pos]
      have h2 : |A - c ^ D| * K * P ≤ |A - c ^ D| * K * 1 :=
        mul_le_mul_of_nonneg_left hbase1 (mul_nonneg (abs_nonneg _) hK_pos.le)
      linarith
    have hterm2 : c ^ D * K * |P - E0| ≤ ε / 2 := by
      have hleM : c ^ D * K ≤ M_c := le_max_right _ _
      calc c ^ D * K * |P - E0|
          ≤ M_c * (ε / (2 * M_c)) :=
            mul_le_mul hleM hpow_close (abs_nonneg _) hMc_pos.le
        _ = ε / 2 := by field_simp [ne_of_gt hMc_pos]
    linarith
  choose δf hδf nf hnf hspec using hsingle
  let S : Finset (Fin s → Fin B) := Finset.univ
  by_cases hS : S.Nonempty
  · let δ := S.inf' hS δf
    let n₀ := max (s + 1) (S.sup nf)
    refine ⟨δ, (Finset.lt_inf'_iff hS).mpr fun d _ => hδf d, n₀, by omega,
      fun n hn m hm d => ?_⟩
    have hδ_le : δ ≤ δf d := Finset.inf'_le δf (Finset.mem_univ d)
    have hnf_le : nf d ≤ n₀ := (Finset.le_sup (Finset.mem_univ d)).trans (le_max_right _ _)
    exact hspec d n (hnf_le.trans hn) m (hm.trans hδ_le)
  · exact ⟨1, one_pos, s + 1, by omega, fun _ _ _ _ d => (hS ⟨d, Finset.mem_univ d⟩).elim⟩

end PoissonLimits

end Papers.arxiv_2302_05245

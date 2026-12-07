module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03176.OptimalFPR

import Mathlib.Analysis.Convex.Jensen
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Region Monotonicity, Sandwiching Equivalence, and Bloom Filter Variants

This module formalizes Appendix D (`main.tex:791–869`) of Vaidya, Knorr, Kraska, and
Mitzenmacher, *Partitioned Learned Bloom Filters* (`arXiv:2006.03176`):

- **Appendix D.2 (`main.tex:818–835`, Eq. `appendix:eq:div_ineq`)**: the log-sum inequality via
  Mathlib's `InformationTheory.convexOn_klFun` / `strictConvexOn_klFun`, exact strictness
  characterization (`<` iff `g₁ / h₁ ≠ g₂ / h₂`), finite-sum log-sum inequality, and
  monotonicity of both KL divergence and optimal constrained backup-filter space under splitting
  a region into two sub-regions.
- **Appendix D.1 (`main.tex:793–815`)**: exact equivalence between a sandwiched learned Bloom
  filter (`f_pre`, `f_bak`) and a 2-region PLBF (`f = ![f_pre * f_bak, f_pre]`), and the
  converse pre-filter factorization of any `k`-region PLBF using `f₀ = max_i f_i` and
  modified region rates `f'_i = f_i / f₀` preserving both overall FPR and total bit budget.
- **Appendix D.3 (`main.tex:837–869`, Eqs. `app:eq:div_save_relative` and
  `app:eq:div_save_relative_simple`)**: exact simplification and monotonicity in the backup
  Bloom filter constant `c` of both absolute and relative space savings, with the corollary
  that gains over standard Bloom filters (`c = log₂ e`) exceed those over optimal Bloom
  filters (`c = 1`).

## Main definitions

- `splitRegionVec`: refines a `k`-region mass vector by splitting region `i₀` into `(a, b)`.
- `sandwichedFPR`, `sandwichedBackupSpace`: overall FPR and backup-filter space of a
  sandwiched learned Bloom filter.
- `absSpaceSaved`, `relSpaceSaved`: absolute and relative space savings (Eqs. `eq:div_save`,
  `app:eq:div_save_relative`).

## Main results

- `logSum_two_le`, `logSum_two_lt_iff`, `logb_two_sum_le`, `logSum_finset_le`:
  log-sum inequality (Eq. `appendix:eq:div_ineq`).
- `klDivBits_le_splitRegionVec`, `backupSpace_optimalFPR_splitRegionVec_le`:
  splitting a region never decreases KL divergence and never increases optimal backup space.
- `sandwiched_equiv_twoRegionPLBF`, `sandwichedPLBF_equiv`:
  exact bit-budget and FPR equivalence for sandwiching (Appendix D.1).
- `relSpaceSaved_eq`, `absSpaceSaved_mono_c`, `relSpaceSaved_mono_c`,
  `standardBloom_gt_optimalBloom_savings`: Bloom filter variant comparison (Appendix D.3).
-/

public section

namespace Papers.arxiv_2006_03176

open InformationTheory
open scoped BigOperators

/-! ### Log-Sum Inequality and Monotonicity in Number of Regions (Appendix D.2) -/

/-- Two-term log-sum inequality (Eq. `appendix:eq:div_ineq`, `main.tex:828`, natural log),
proved directly via convexity of `InformationTheory.klFun` on `[0, ∞)`. -/
theorem logSum_two_le {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) ≤
      g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂) := by
  have hsum : 0 < h₁ + h₂ := add_pos hh₁ hh₂
  let w₁ : ℝ := h₁ / (h₁ + h₂)
  let w₂ : ℝ := h₂ / (h₁ + h₂)
  have hw₁ : 0 ≤ w₁ := div_nonneg (le_of_lt hh₁) (le_of_lt hsum)
  have hw₂ : 0 ≤ w₂ := div_nonneg (le_of_lt hh₂) (le_of_lt hsum)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  have hx₁ : g₁ / h₁ ∈ Set.Ici (0 : ℝ) := div_nonneg hg₁ (le_of_lt hh₁)
  have hx₂ : g₂ / h₂ ∈ Set.Ici (0 : ℝ) := div_nonneg hg₂ (le_of_lt hh₂)
  have hj := convexOn_klFun.2 hx₁ hx₂ hw₁ hw₂ hw_sum
  have hcomb : w₁ • (g₁ / h₁) + w₂ • (g₂ / h₂) = (g₁ + g₂) / (h₁ + h₂) := by
    dsimp only [w₁, w₂, smul_eq_mul]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  rw [hcomb] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hsum)
  have hlhs : (h₁ + h₂) * klFun ((g₁ + g₂) / (h₁ + h₂)) =
      (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) + (h₁ + h₂) - (g₁ + g₂) := by
    rw [klFun_apply]
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  have hrhs : (h₁ + h₂) * (w₁ • klFun (g₁ / h₁) + w₂ • klFun (g₂ / h₂)) =
      g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂) + (h₁ + h₂) - (g₁ + g₂) := by
    simp only [smul_eq_mul, klFun_apply, w₁, w₂]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
    ring
  linarith

/-- Exact strictness characterization of the two-term log-sum inequality (`main.tex:533, 821–828`):
strict inequality holds if and only if the two sub-regions have distinct density ratios
`g₁ / h₁ ≠ g₂ / h₂`. -/
theorem logSum_two_lt_iff {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) <
      g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂) ↔ g₁ / h₁ ≠ g₂ / h₂ := by
  have hsum : 0 < h₁ + h₂ := add_pos hh₁ hh₂
  let w₁ : ℝ := h₁ / (h₁ + h₂)
  let w₂ : ℝ := h₂ / (h₁ + h₂)
  have hw₁ : 0 < w₁ := div_pos hh₁ hsum
  have hw₂ : 0 < w₂ := div_pos hh₂ hsum
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  have hcomb : w₁ • (g₁ / h₁) + w₂ • (g₂ / h₂) = (g₁ + g₂) / (h₁ + h₂) := by
    dsimp only [w₁, w₂, smul_eq_mul]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  have hlhs : (h₁ + h₂) * klFun ((g₁ + g₂) / (h₁ + h₂)) =
      (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) + (h₁ + h₂) - (g₁ + g₂) := by
    rw [klFun_apply]
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
  have hrhs : (h₁ + h₂) * (w₁ • klFun (g₁ / h₁) + w₂ • klFun (g₂ / h₂)) =
      g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂) + (h₁ + h₂) - (g₁ + g₂) := by
    simp only [smul_eq_mul, klFun_apply, w₁, w₂]
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
    have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
    field_simp
    ring
  constructor
  · intro hlt heq
    have hmid : (g₁ + g₂) / (h₁ + h₂) = g₁ / h₁ := by
      have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
      have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
      have hsum_ne : h₁ + h₂ ≠ 0 := ne_of_gt hsum
      have hcross : g₁ * h₂ = g₂ * h₁ := (div_eq_div_iff hh₁_ne hh₂_ne).mp heq
      rw [div_eq_div_iff hsum_ne hh₁_ne]
      linarith
    rw [hmid, ← heq] at hlt
    linarith
  · intro hne
    have hx₁ : g₁ / h₁ ∈ Set.Ici (0 : ℝ) := div_nonneg hg₁ (le_of_lt hh₁)
    have hx₂ : g₂ / h₂ ∈ Set.Ici (0 : ℝ) := div_nonneg hg₂ (le_of_lt hh₂)
    have hj := strictConvexOn_klFun.2 hx₁ hx₂ hne hw₁ hw₂ hw_sum
    rw [hcomb] at hj
    have hmul := mul_lt_mul_of_pos_left hj hsum
    linarith

/-- Base-2 log-sum inequality (Eq. `appendix:eq:div_ineq`, `main.tex:828`). -/
theorem logb_two_sum_le {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (g₁ + g₂) * Real.logb 2 ((g₁ + g₂) / (h₁ + h₂)) ≤
      g₁ * Real.logb 2 (g₁ / h₁) + g₂ * Real.logb 2 (g₂ / h₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := div_le_div_of_nonneg_right (logSum_two_le hg₁ hg₂ hh₁ hh₂) (le_of_lt hlog2)
  simp only [Real.logb]
  have h1 : (g₁ + g₂) * (Real.log ((g₁ + g₂) / (h₁ + h₂)) / Real.log 2) =
      (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) / Real.log 2 := by ring
  have h2 : g₁ * (Real.log (g₁ / h₁) / Real.log 2) + g₂ * (Real.log (g₂ / h₂) / Real.log 2) =
      (g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂)) / Real.log 2 := by ring
  linarith

/-- Strictness characterization of the base-2 log-sum inequality. -/
theorem logb_two_sum_lt_iff {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (g₁ + g₂) * Real.logb 2 ((g₁ + g₂) / (h₁ + h₂)) <
      g₁ * Real.logb 2 (g₁ / h₁) + g₂ * Real.logb 2 (g₂ / h₂) ↔ g₁ / h₁ ≠ g₂ / h₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← logSum_two_lt_iff hg₁ hg₂ hh₁ hh₂]
  simp only [Real.logb]
  have h1 : (g₁ + g₂) * (Real.log ((g₁ + g₂) / (h₁ + h₂)) / Real.log 2) =
      (g₁ + g₂) * Real.log ((g₁ + g₂) / (h₁ + h₂)) / Real.log 2 := by ring
  have h2 : g₁ * (Real.log (g₁ / h₁) / Real.log 2) + g₂ * (Real.log (g₂ / h₂) / Real.log 2) =
      (g₁ * Real.log (g₁ / h₁) + g₂ * Real.log (g₂ / h₂)) / Real.log 2 := by ring
  rw [h1, h2, div_lt_div_iff_of_pos_right hlog2]

/-- General finite-sum log-sum inequality via Jensen's inequality on `klFun`. -/
theorem logSum_finset_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g h : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 < h i) :
    (∑ i ∈ s, g i) * Real.log ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) ≤
      ∑ i ∈ s, g i * Real.log (g i / h i) := by
  have hH : 0 < ∑ i ∈ s, h i := Finset.sum_pos hh hs
  have hH_ne : ∑ i ∈ s, h i ≠ 0 := ne_of_gt hH
  let w : ι → ℝ := fun i ↦ h i / ∑ j ∈ s, h j
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ div_nonneg (le_of_lt (hh i hi)) (le_of_lt hH)
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div, div_self hH_ne]
  have hmem : ∀ i ∈ s, g i / h i ∈ Set.Ici (0 : ℝ) := fun i hi ↦
    div_nonneg (hg i hi) (le_of_lt (hh i hi))
  have hj := convexOn_klFun.map_sum_le hw0 hw1 hmem
  have hcomb : ∑ i ∈ s, w i • (g i / h i) = (∑ i ∈ s, g i) / (∑ i ∈ s, h i) := by
    simp only [w, smul_eq_mul]
    have hterm : ∀ i ∈ s, h i / (∑ j ∈ s, h j) * (g i / h i) = g i / (∑ j ∈ s, h j) := by
      intro i hi
      have hhi_ne : h i ≠ 0 := ne_of_gt (hh i hi)
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rw [hcomb] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hH)
  have hlhs : (∑ i ∈ s, h i) * klFun ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) =
      (∑ i ∈ s, g i) * Real.log ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) +
        (∑ i ∈ s, h i) - (∑ i ∈ s, g i) := by
    rw [klFun_apply]
    field_simp
  have hrhs : (∑ i ∈ s, h i) * ∑ i ∈ s, w i • klFun (g i / h i) =
      (∑ i ∈ s, g i * Real.log (g i / h i)) + (∑ i ∈ s, h i) - (∑ i ∈ s, g i) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ s, (∑ j ∈ s, h j) * (w i • klFun (g i / h i)) =
        g i * Real.log (g i / h i) + h i - g i := by
      intro i hi
      simp only [w, smul_eq_mul, klFun_apply]
      have hhi_ne : h i ≠ 0 := ne_of_gt (hh i hi)
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Base-2 finite-sum log-sum inequality. -/
theorem logb_finset_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g h : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 < h i) :
    (∑ i ∈ s, g i) * Real.logb 2 ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) ≤
      ∑ i ∈ s, g i * Real.logb 2 (g i / h i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right (logSum_finset_le hs hg hh) (le_of_lt hlog2)
  have hlhs : (∑ i ∈ s, g i) * Real.logb 2 ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) =
      (∑ i ∈ s, g i) * Real.log ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / Real.log 2 := by
    rw [Real.logb]; ring
  have hrhs : ∑ i ∈ s, g i * Real.logb 2 (g i / h i) =
      (∑ i ∈ s, g i * Real.log (g i / h i)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.logb]; ring
  linarith

/-- Refine a `k`-region vector `v` into a `(k + 1)`-region vector by splitting region `i₀`
into two entries `a` (at `i₀.castSucc`) and `b` (at `i₀.succ`), shifting later entries by 1. -/
def splitRegionVec {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ) (j : Fin (k + 1)) : ℝ :=
  if hj : j.val < i₀.val then v ⟨j.val, lt_trans hj i₀.isLt⟩
  else if j.val = i₀.val then a
  else if j.val = i₀.val + 1 then b
  else v ⟨j.val - 1, by omega⟩

/-- Value of `splitRegionVec` at indices strictly before `i₀`. -/
theorem splitRegionVec_of_lt {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ)
    {j : Fin (k + 1)} (hj : j.val < i₀.val) :
    splitRegionVec v i₀ a b j = v ⟨j.val, lt_trans hj i₀.isLt⟩ := by
  unfold splitRegionVec
  simp only [hj, ↓reduceDIte]

/-- Value of `splitRegionVec` at the left split sub-region `j.val = i₀.val`. -/
theorem splitRegionVec_of_eq {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ)
    {j : Fin (k + 1)} (hj : j.val = i₀.val) :
    splitRegionVec v i₀ a b j = a := by
  unfold splitRegionVec
  have hnotlt : ¬ (j.val < i₀.val) := by omega
  simp only [hnotlt, ↓reduceDIte]
  simp only [hj, ↓reduceIte]

/-- Value of `splitRegionVec` at the right split sub-region `j.val = i₀.val + 1`. -/
theorem splitRegionVec_of_eq_succ {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ)
    {j : Fin (k + 1)} (hj : j.val = i₀.val + 1) :
    splitRegionVec v i₀ a b j = b := by
  unfold splitRegionVec
  have hnotlt : ¬ (j.val < i₀.val) := by omega
  have hnoteq : ¬ (j.val = i₀.val) := by omega
  simp only [hnotlt, ↓reduceDIte]
  simp only [hnoteq, ↓reduceIte]
  simp only [hj, ↓reduceIte]

/-- Value of `splitRegionVec` at indices strictly after `i₀ + 1`. -/
theorem splitRegionVec_of_gt_succ {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ)
    {j : Fin (k + 1)} (hj : i₀.val + 1 < j.val) :
    splitRegionVec v i₀ a b j = v ⟨j.val - 1, by omega⟩ := by
  unfold splitRegionVec
  have hnotlt : ¬ (j.val < i₀.val) := by omega
  have hnoteq : ¬ (j.val = i₀.val) := by omega
  have hnoteq1 : ¬ (j.val = i₀.val + 1) := by omega
  simp only [hnotlt, hnoteq, hnoteq1, ↓reduceDIte, ↓reduceIte]

/-- Sum of `splitRegionVec v i₀ a b` over all `k + 1` regions equals the sum of `v` minus
`v i₀` plus `a + b`. -/
theorem sum_splitRegionVec {k : ℕ} (v : Fin k → ℝ) (i₀ : Fin k) (a b : ℝ) :
    ∑ j : Fin (k + 1), splitRegionVec v i₀ a b j = (∑ i : Fin k, v i) - v i₀ + a + b := by
  have hsplit :
      ∑ j : Fin (k + 1), splitRegionVec v i₀ a b j =
        splitRegionVec v i₀ a b i₀.castSucc + splitRegionVec v i₀ a b i₀.succ +
          ∑ j ∈ (Finset.univ.erase i₀.castSucc).erase i₀.succ, splitRegionVec v i₀ a b j := by
    have hne : i₀.succ ≠ i₀.castSucc := by
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    have hmem : i₀.succ ∈ Finset.univ.erase i₀.castSucc :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀.castSucc),
      ← Finset.add_sum_erase _ _ hmem]
    ring
  have h1 : splitRegionVec v i₀ a b i₀.castSucc = a := by
    unfold splitRegionVec
    simp only [Fin.val_castSucc, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have h2 : splitRegionVec v i₀ a b i₀.succ = b := by
    unfold splitRegionVec
    have hnotlt : ¬ (i₀.val + 1 < i₀.val) := by omega
    have hnoteq : ¬ (i₀.val + 1 = i₀.val) := by omega
    simp only [Fin.val_succ, hnotlt, hnoteq, ↓reduceDIte, ↓reduceIte]
  have hrest :
      ∑ j ∈ (Finset.univ.erase i₀.castSucc).erase i₀.succ, splitRegionVec v i₀ a b j =
        ∑ i ∈ Finset.univ.erase i₀, v i := by
    refine Finset.sum_bij
      (fun j hj ↦ if hlt : j.val < i₀.val then ⟨j.val, lt_trans hlt i₀.isLt⟩
        else ⟨j.val - 1, by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hne1 : j.val ≠ i₀.val + 1 := fun h ↦ hj.1 (Fin.ext h)
          have hne2 : j.val ≠ i₀.val := fun h ↦ hj.2 (Fin.ext h)
          omega⟩)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      have hne1 : j.val ≠ i₀.val + 1 := fun h ↦ hj.1 (Fin.ext h)
      have hne2 : j.val ≠ i₀.val := fun h ↦ hj.2 (Fin.ext h)
      split_ifs with hlt
      · intro heq; exact absurd (congrArg Fin.val heq) (ne_of_lt hlt)
      · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₂
      have hne1₁ : j₁.val ≠ i₀.val + 1 := fun h ↦ hj₁.1 (Fin.ext h)
      have hne2₁ : j₁.val ≠ i₀.val := fun h ↦ hj₁.2 (Fin.ext h)
      have hne1₂ : j₂.val ≠ i₀.val + 1 := fun h ↦ hj₂.1 (Fin.ext h)
      have hne2₂ : j₂.val ≠ i₀.val := fun h ↦ hj₂.2 (Fin.ext h)
      split_ifs at heq with hlt₁ hlt₂ hlt₂
      · exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      · have := congrArg Fin.val heq; dsimp only at this; omega
      · have := congrArg Fin.val heq; dsimp only at this; omega
      · exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      by_cases hlt : i.val < i₀.val
      · refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega⟩
        · simp only [hlt, ↓reduceDIte]
      · refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          have hne : i.val ≠ i₀.val := fun h ↦ hi (Fin.ext h)
          exact ⟨fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega⟩
        · have hnotlt : ¬ (i.val + 1 < i₀.val) := by omega
          simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel]
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hne1 : j.val ≠ i₀.val + 1 := fun h ↦ hj.1 (Fin.ext h)
      have hne2 : j.val ≠ i₀.val := fun h ↦ hj.2 (Fin.ext h)
      unfold splitRegionVec
      simp only [hne2, hne1, ↓reduceIte]
      split_ifs <;> rfl
  have horig : ∑ i : Fin k, v i = v i₀ + ∑ i ∈ Finset.univ.erase i₀, v i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  rw [hsplit, h1, h2, hrest]
  linarith

/-- Splitting region `i₀` into two sub-regions `(g₁, g₂)` and `(h₁, h₂)` never decreases the
KL divergence `klDivBits` (Appendix D.2, `main.tex:820–832`). -/
theorem klDivBits_le_splitRegionVec {k : ℕ} {g h : Fin k → ℝ} (i₀ : Fin k)
    {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hge : g₁ + g₂ = g i₀) (hhe : h₁ + h₂ = h i₀) :
    klDivBits g h ≤ klDivBits (splitRegionVec g i₀ g₁ g₂) (splitRegionVec h i₀ h₁ h₂) := by
  rw [klDivBits_eq_sum, klDivBits_eq_sum]
  let term : Fin k → ℝ := fun i ↦ g i * Real.logb 2 (g i / h i)
  have hpoint : ∀ j : Fin (k + 1),
      splitRegionVec g i₀ g₁ g₂ j *
          Real.logb 2 (splitRegionVec g i₀ g₁ g₂ j / splitRegionVec h i₀ h₁ h₂ j) =
        splitRegionVec term i₀ (g₁ * Real.logb 2 (g₁ / h₁)) (g₂ * Real.logb 2 (g₂ / h₂)) j := by
    intro j
    unfold splitRegionVec term
    split_ifs <;> rfl
  simp_rw [hpoint, sum_splitRegionVec]
  have hineq := logb_two_sum_le hg₁ hg₂ hh₁ hh₂
  rw [hge, hhe] at hineq
  dsimp only [term]
  linarith

/-- Splitting region `i₀` strictly increases `klDivBits` if and only if the two sub-regions have
distinct key-to-non-key density ratios `g₁ / h₁ ≠ g₂ / h₂` (`main.tex:533, 821–828`). -/
theorem klDivBits_lt_splitRegionVec_iff {k : ℕ} {g h : Fin k → ℝ} (i₀ : Fin k)
    {g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hge : g₁ + g₂ = g i₀) (hhe : h₁ + h₂ = h i₀) :
    klDivBits g h < klDivBits (splitRegionVec g i₀ g₁ g₂) (splitRegionVec h i₀ h₁ h₂) ↔
      g₁ / h₁ ≠ g₂ / h₂ := by
  rw [klDivBits_eq_sum, klDivBits_eq_sum]
  let term : Fin k → ℝ := fun i ↦ g i * Real.logb 2 (g i / h i)
  have hpoint : ∀ j : Fin (k + 1),
      splitRegionVec g i₀ g₁ g₂ j *
          Real.logb 2 (splitRegionVec g i₀ g₁ g₂ j / splitRegionVec h i₀ h₁ h₂ j) =
        splitRegionVec term i₀ (g₁ * Real.logb 2 (g₁ / h₁)) (g₂ * Real.logb 2 (g₂ / h₂)) j := by
    intro j
    unfold splitRegionVec term
    split_ifs <;> rfl
  simp_rw [hpoint, sum_splitRegionVec]
  have hiff := logb_two_sum_lt_iff hg₁ hg₂ hh₁ hh₂
  rw [hge, hhe] at hiff
  dsimp only [term]
  rw [← hiff]
  constructor <;> intro h' <;> linarith

/-- Splitting a region never increases the optimal constrained backup Bloom filter space
(Appendix D.2 & Section 3.3.3, `main.tex:457, 832`). -/
theorem backupSpace_optimalFPR_splitRegionVec_le {k : ℕ} {S_size c F : ℝ}
    {g h : Fin k → ℝ} (i₀ : Fin k) {g₁ g₂ h₁ h₂ : ℝ}
    (hS : 0 ≤ S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hge : g₁ + g₂ = g i₀) (hhe : h₁ + h₂ = h i₀) :
    let g' := splitRegionVec g i₀ g₁ g₂
    let h' := splitRegionVec h i₀ h₁ h₂
    backupSpace S_size c g' (optimalFPR g' h' F) ≤
      backupSpace S_size c g (optimalFPR g h F) := by
  intro g' h'
  have hg' : ∀ j, 0 < g' j := fun j ↦ by
    dsimp only [g', splitRegionVec]
    split_ifs
    · exact hg _
    · exact hg₁
    · exact hg₂
    · exact hg _
  have hh' : ∀ j, 0 < h' j := fun j ↦ by
    dsimp only [h', splitRegionVec]
    split_ifs
    · exact hh _
    · exact hh₁
    · exact hh₂
    · exact hh _
  have hsumg' : ∑ j, g' j = 1 := by
    dsimp only [g']
    rw [sum_splitRegionVec]
    linarith
  have hsumh' : ∑ j, h' j = 1 := by
    dsimp only [h']
    rw [sum_splitRegionVec]
    linarith
  let f := optimalFPR g h F
  have hf_feas : IsGeneralFeasible h F f := optimalFPR_feasible hF0 hF1 hg hh hsumg hsumh
  let f' : Fin (k + 1) → ℝ := splitRegionVec f i₀ (f i₀) (f i₀)
  have hf'_feas : IsGeneralFeasible h' F f' := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp only [f', splitRegionVec]
      split_ifs <;> exact hf_feas.pos _
    · dsimp only [f', splitRegionVec]
      split_ifs <;> exact hf_feas.le_one _
    · rw [overallFPR_eq_sum]
      have hpt : ∀ j : Fin (k + 1),
          h' j * f' j = splitRegionVec (fun i ↦ h i * f i) i₀ (h₁ * f i₀) (h₂ * f i₀) j := by
        intro j
        dsimp only [h', f', splitRegionVec]
        split_ifs <;> rfl
      simp_rw [hpt, sum_splitRegionVec]
      have htot : (∑ i : Fin k, h i * f i) - h i₀ * f i₀ + h₁ * f i₀ + h₂ * f i₀ =
          overallFPR h f := by
        rw [overallFPR_eq_sum, ← hhe]
        ring
      rw [htot]
      exact hf_feas.fpr_le
  have hspace_eq : backupSpace S_size c g' f' = backupSpace S_size c g f := by
    rw [backupSpace_eq_sum, backupSpace_eq_sum]
    have hpt : ∀ j : Fin (k + 1),
        S_size * g' j * (c * Real.logb 2 (1 / f' j)) =
          splitRegionVec (fun i ↦ S_size * g i * (c * Real.logb 2 (1 / f i))) i₀
            (S_size * g₁ * (c * Real.logb 2 (1 / f i₀)))
            (S_size * g₂ * (c * Real.logb 2 (1 / f i₀))) j := by
      intro j
      dsimp only [g', f', splitRegionVec]
      split_ifs <;> rfl
    simp_rw [hpt, sum_splitRegionVec]
    rw [← hge]
    ring
  calc
    backupSpace S_size c g' (optimalFPR g' h' F) ≤ backupSpace S_size c g' f' :=
      backupSpace_optimalFPR_le hS hc hF0 hF1 hg' hh' hsumg' hsumh' hf'_feas
    _ = backupSpace S_size c g f := hspace_eq

/-! ### Sandwiching as a Special Case and Sandwiched PLBF (Appendix D.1) -/

/-- Overall false positive rate of a sandwiched learned Bloom filter with pre-filter FPR `f_pre`,
backup-filter FPR `f_bak`, and non-key probability mass `h₁ = H(t)` below threshold `t`
(Appendix D.1, `main.tex:796–803`). -/
def sandwichedFPR (h₁ f_pre f_bak : ℝ) : ℝ :=
  h₁ * (f_pre * f_bak) + (1 - h₁) * f_pre

/-- Total Bloom-filter bit budget (excluding the learned model) of a sandwiched learned Bloom
filter with key fraction `g₁ = G(t)` below threshold `t` (`main.tex:796–803`). -/
noncomputable def sandwichedBackupSpace (S_size c g₁ f_pre f_bak : ℝ) : ℝ :=
  S_size * c * Real.logb 2 (1 / f_pre) + S_size * g₁ * c * Real.logb 2 (1 / f_bak)

/-- Equivalence Theorem 1 (Appendix D.1, `main.tex:800–803`): a sandwiched learned Bloom filter
with pre-filter FPR `f_pre` and backup FPR `f_bak` achieves the exact same overall FPR and exact
same backup-filter bit budget as a 2-region PLBF with region FPRs `![f_pre * f_bak, f_pre]`. -/
theorem sandwiched_equiv_twoRegionPLBF (S_size c g₁ h₁ f_pre f_bak : ℝ)
    (hf_pre : 0 < f_pre) (hf_bak : 0 < f_bak) :
    let g : Fin 2 → ℝ := ![g₁, 1 - g₁]
    let h : Fin 2 → ℝ := ![h₁, 1 - h₁]
    let f : Fin 2 → ℝ := ![f_pre * f_bak, f_pre]
    overallFPR h f = sandwichedFPR h₁ f_pre f_bak ∧
      backupSpace S_size c g f = sandwichedBackupSpace S_size c g₁ f_pre f_bak := by
  intro g h f
  constructor
  · rw [overallFPR_eq_sum, Fin.sum_univ_two]
    rfl
  · rw [backupSpace_eq_sum, Fin.sum_univ_two]
    unfold sandwichedBackupSpace
    simp only [g, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdiv : 1 / (f_pre * f_bak) = (1 / f_pre) * (1 / f_bak) := by
      have h1 : f_pre ≠ 0 := ne_of_gt hf_pre
      have h2 : f_bak ≠ 0 := ne_of_gt hf_bak
      field_simp
    rw [hdiv, Real.logb_mul (by positivity) (by positivity)]
    ring

/-- Equivalence Theorem 2 — Sandwiched PLBF (Appendix D.1, `main.tex:805–807`):
for any `k`-region PLBF (`k ≥ 1`) with `0 < f_i ≤ 1`, pulling out an initial pre-filter of
FPR `f₀ = max_i f_i` and modifying region backup filters to `f'_i = f_i / f₀` preserves BOTH
the overall FPR and the total backup-filter bit budget, yields `0 < f'_i ≤ 1` with some
`f'_i = 1`, and strictly reduces learned-model evaluations whenever `∀ i, f_i < 1`. -/
theorem sandwichedPLBF_equiv {k : ℕ} (hk : 0 < k) {S_size c : ℝ} {g h f : Fin k → ℝ}
    (hsumg : ∑ i : Fin k, g i = 1)
    (hf0 : ∀ i, 0 < f i) (hf1 : ∀ i, f i ≤ 1) :
    let ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let f₀ : ℝ := Finset.univ.sup' ne f
    let f' : Fin k → ℝ := fun i ↦ f i / f₀
    0 < f₀ ∧ f₀ ≤ 1 ∧
      ((∀ i, f i < 1) → f₀ < 1) ∧
      (∀ i, 0 < f' i ∧ f' i ≤ 1) ∧
      (∃ i, f' i = 1) ∧
      (∑ i : Fin k, h i * (f₀ * f' i)) = overallFPR h f ∧
      S_size * c * Real.logb 2 (1 / f₀) + backupSpace S_size c g f' =
        backupSpace S_size c g f := by
  intro ne f₀ f'
  have hf₀_ge : ∀ i : Fin k, f i ≤ f₀ := fun i ↦ Finset.le_sup' f (Finset.mem_univ i)
  have hf₀_pos : 0 < f₀ := lt_of_lt_of_le (hf0 ⟨0, hk⟩) (hf₀_ge ⟨0, hk⟩)
  have hf₀_ne : f₀ ≠ 0 := ne_of_gt hf₀_pos
  have hf₀_le1 : f₀ ≤ 1 := Finset.sup'_le ne f fun i _ ↦ hf1 i
  refine ⟨hf₀_pos, hf₀_le1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt1
    exact (Finset.sup'_lt_iff ne).mpr fun i _ ↦ hlt1 i
  · intro i
    exact ⟨div_pos (hf0 i) hf₀_pos, (div_le_one hf₀_pos).mpr (hf₀_ge i)⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ne f
    exact ⟨i, by dsimp only [f']; rw [← hi, div_self hf₀_ne]⟩
  · rw [overallFPR_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f']
    field_simp
  · rw [backupSpace_eq_sum, backupSpace_eq_sum]
    have hsplit : S_size * c * Real.logb 2 (1 / f₀) =
        ∑ i : Fin k, S_size * g i * (c * Real.logb 2 (1 / f₀)) := by
      have hfactor : ∀ i : Fin k,
          S_size * g i * (c * Real.logb 2 (1 / f₀)) =
            (S_size * c * Real.logb 2 (1 / f₀)) * g i := fun i ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, hsumg, mul_one]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f']
    have hfi_ne : f i ≠ 0 := ne_of_gt (hf0 i)
    have hdiv : 1 / (f i / f₀) = f₀ / f i := by field_simp
    have hmul : (1 / f₀) * (f₀ / f i) = 1 / f i := by field_simp
    have hlog : Real.logb 2 (1 / f₀) + Real.logb 2 (1 / (f i / f₀)) = Real.logb 2 (1 / f i) := by
      rw [hdiv, ← Real.logb_mul (by positivity) (by positivity), hmul]
    calc
      S_size * g i * (c * Real.logb 2 (1 / f₀)) +
          S_size * g i * (c * Real.logb 2 (1 / (f i / f₀))) =
          S_size * g i * (c * (Real.logb 2 (1 / f₀) + Real.logb 2 (1 / (f i / f₀)))) := by ring
      _ = S_size * g i * (c * Real.logb 2 (1 / f i)) := by rw [hlog]

/-! ### Bloom Filter Variants: Absolute & Relative Space Savings (Appendix D.3) -/

/-- Absolute space saved by PLBF over a baseline Bloom filter with space constant `c`
(Eq. `eq:div_save`, `main.tex:398, 843`). -/
noncomputable def absSpaceSaved {k : ℕ} (S_size c modelSize : ℝ) (g h : Fin k → ℝ) : ℝ :=
  c * (S_size * klDivBits g h) - modelSize

/-- Relative space saved by PLBF divided by the baseline Bloom filter space
(Eq. `app:eq:div_save_relative`, `main.tex:853`). -/
noncomputable def relSpaceSaved {k : ℕ} (S_size c modelSize F : ℝ) (g h : Fin k → ℝ) : ℝ :=
  absSpaceSaved S_size c modelSize g h / baselineBloomSpace S_size c F

/-- Algebraic simplification of relative space saved
(Eq. `app:eq:div_save_relative_simple`, `main.tex:863`). -/
theorem relSpaceSaved_eq {k : ℕ} {S_size c modelSize F : ℝ} {g h : Fin k → ℝ}
    (hS : S_size ≠ 0) (hc : c ≠ 0) (hlogF : Real.logb 2 (1 / F) ≠ 0) :
    relSpaceSaved S_size c modelSize F g h =
      klDivBits g h / Real.logb 2 (1 / F) -
        modelSize / (c * S_size * Real.logb 2 (1 / F)) := by
  unfold relSpaceSaved absSpaceSaved
  rw [baselineBloomSpace_eq_mul]
  field_simp

/-- Absolute space saved is nondecreasing in the Bloom filter space constant `c`
(`main.tex:844`). -/
theorem absSpaceSaved_mono_c {k : ℕ} {S_size c₁ c₂ modelSize : ℝ} {g h : Fin k → ℝ}
    (hS : 0 ≤ S_size) (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) (hc : c₁ ≤ c₂) :
    absSpaceSaved S_size c₁ modelSize g h ≤ absSpaceSaved S_size c₂ modelSize g h := by
  unfold absSpaceSaved
  have hkl : 0 ≤ klDivBits g h := klDivBits_nonneg hg0 hh0 hsumg hsumh
  have hprod : 0 ≤ S_size * klDivBits g h := mul_nonneg hS hkl
  have := mul_le_mul_of_nonneg_right hc hprod
  linarith

/-- Absolute space saved is strictly increasing in `c` whenever `|S| > 0` and `g ≠ h`
(`main.tex:844`). -/
theorem absSpaceSaved_strictMono_c {k : ℕ} {S_size c₁ c₂ modelSize : ℝ} {g h : Fin k → ℝ}
    (hS : 0 < S_size) (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1)
    (hne : g ≠ h) (hc : c₁ < c₂) :
    absSpaceSaved S_size c₁ modelSize g h < absSpaceSaved S_size c₂ modelSize g h := by
  unfold absSpaceSaved
  have hkl_ge : 0 ≤ klDivBits g h := klDivBits_nonneg hg0 hh0 hsumg hsumh
  have hkl_ne : klDivBits g h ≠ 0 := by
    intro h0
    exact hne ((klDivBits_eq_zero_iff hg0 hh0 hsumg hsumh).mp h0)
  have hkl_pos : 0 < klDivBits g h := lt_of_le_of_ne hkl_ge (Ne.symm hkl_ne)
  have hprod : 0 < S_size * klDivBits g h := mul_pos hS hkl_pos
  have := mul_lt_mul_of_pos_right hc hprod
  linarith

/-- Relative space saved is nondecreasing in the Bloom filter space constant `c > 0`
(`main.tex:867`). -/
theorem relSpaceSaved_mono_c {k : ℕ} {S_size c₁ c₂ modelSize F : ℝ} {g h : Fin k → ℝ}
    (hS : 0 < S_size) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hM : 0 ≤ modelSize) (hF0 : 0 < F) (hF1 : F < 1) :
    relSpaceSaved S_size c₁ modelSize F g h ≤ relSpaceSaved S_size c₂ modelSize F g h := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  have h1F : 1 < 1 / F := (one_lt_div hF0).mpr hF1
  have hlogF : 0 < Real.logb 2 (1 / F) := Real.logb_pos (by norm_num) h1F
  rw [relSpaceSaved_eq (ne_of_gt hS) (ne_of_gt hc₁) (ne_of_gt hlogF),
    relSpaceSaved_eq (ne_of_gt hS) (ne_of_gt hc₂) (ne_of_gt hlogF)]
  have hden1 : 0 < c₁ * S_size * Real.logb 2 (1 / F) := by positivity
  have hden_le : c₁ * S_size * Real.logb 2 (1 / F) ≤ c₂ * S_size * Real.logb 2 (1 / F) := by
    have hprod : 0 < S_size * Real.logb 2 (1 / F) := mul_pos hS hlogF
    nlinarith
  have hdiv : modelSize / (c₂ * S_size * Real.logb 2 (1 / F)) ≤
      modelSize / (c₁ * S_size * Real.logb 2 (1 / F)) :=
    div_le_div_of_nonneg_left hM hden1 hden_le
  linarith

/-- Relative space saved is strictly increasing in `c > 0` whenever `modelSize > 0`
(`main.tex:867`). -/
theorem relSpaceSaved_strictMono_c {k : ℕ} {S_size c₁ c₂ modelSize F : ℝ} {g h : Fin k → ℝ}
    (hS : 0 < S_size) (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hM : 0 < modelSize) (hF0 : 0 < F) (hF1 : F < 1) :
    relSpaceSaved S_size c₁ modelSize F g h < relSpaceSaved S_size c₂ modelSize F g h := by
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc
  have h1F : 1 < 1 / F := (one_lt_div hF0).mpr hF1
  have hlogF : 0 < Real.logb 2 (1 / F) := Real.logb_pos (by norm_num) h1F
  rw [relSpaceSaved_eq (ne_of_gt hS) (ne_of_gt hc₁) (ne_of_gt hlogF),
    relSpaceSaved_eq (ne_of_gt hS) (ne_of_gt hc₂) (ne_of_gt hlogF)]
  have hden1 : 0 < c₁ * S_size * Real.logb 2 (1 / F) := by positivity
  have hden_lt : c₁ * S_size * Real.logb 2 (1 / F) < c₂ * S_size * Real.logb 2 (1 / F) := by
    have hprod : 0 < S_size * Real.logb 2 (1 / F) := mul_pos hS hlogF
    nlinarith
  have hdiv : modelSize / (c₂ * S_size * Real.logb 2 (1 / F)) <
      modelSize / (c₁ * S_size * Real.logb 2 (1 / F)) :=
    div_lt_div_of_pos_left hM hden1 hden_lt
  linarith

/-- Corollary (Appendix D.3, `main.tex:868`): both absolute and relative space savings of PLBF
are strictly larger for a standard Bloom filter (`c = log₂ e`) than for a theoretically optimal
Bloom filter (`c = 1`), whenever `|S| > 0`, `modelSize > 0`, `0 < F < 1`, and `g ≠ h`. -/
theorem standardBloom_gt_optimalBloom_savings {k : ℕ} {S_size modelSize F : ℝ}
    {g h : Fin k → ℝ} (hS : 0 < S_size) (hM : 0 < modelSize) (hF0 : 0 < F) (hF1 : F < 1)
    (hg0 : ∀ i, 0 ≤ g i) (hh0 : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) (hsumh : ∑ i : Fin k, h i = 1) (hne : g ≠ h) :
    absSpaceSaved S_size 1 modelSize g h <
        absSpaceSaved S_size standardBloomOptimalConst modelSize g h ∧
      relSpaceSaved S_size 1 modelSize F g h <
        relSpaceSaved S_size standardBloomOptimalConst modelSize F g h :=
  ⟨absSpaceSaved_strictMono_c hS hg0 hh0 hsumg hsumh hne one_lt_standardBloomOptimalConst,
   relSpaceSaved_strictMono_c hS zero_lt_one one_lt_standardBloomOptimalConst hM hF0 hF1⟩

end Papers.arxiv_2006_03176

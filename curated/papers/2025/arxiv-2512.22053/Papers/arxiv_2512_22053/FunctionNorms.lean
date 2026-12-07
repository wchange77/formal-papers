/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. Shalgin, "Local identifiability of a
   parameter function in a system of differential equations", arXiv:2512.22053v1,
   https://arxiv.org/abs/2512.22053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval Supremum and $L^1$ Function Norms

This module develops interval supremum and $L^1$ norms for vector-valued functions `q : ℝ → E`
with `[NormedAddCommGroup E]` on closed real intervals `[a, b]`:

* **Interval supremum norm** `Papers.arxiv_2512_22053.supNormOn`:
  nonnegativity, pointwise norm bounds, upper-bound characterization, vanishing and strict
  positivity criteria, subadditivity, triangle inequalities, negation/scaling homogeneity,
  congruence, and subinterval monotonicity.
* **Interval $L^1$ norm** `Papers.arxiv_2512_22053.l1NormOn`:
  nonnegativity, vanishing and strict positivity criteria (for both `a < b` and `a ≤ b`),
  subadditivity, triangle inequalities, negation/scaling homogeneity, $L^1$-by-supremum bounds,
  interval additivity (`l1NormOn_split`), pointwise norm monotonicity, congruence, and
  subinterval monotonicity.

## Main declarations

* `Papers.arxiv_2512_22053.supNormOn`, `Papers.arxiv_2512_22053.supNormOn_def`,
  `Papers.arxiv_2512_22053.supNormOn_zero`, `Papers.arxiv_2512_22053.supNormOn_self`,
  `Papers.arxiv_2512_22053.supNormOn_nonneg`, `Papers.arxiv_2512_22053.norm_le_supNormOn`,
  `Papers.arxiv_2512_22053.supNormOn_le_iff`, `Papers.arxiv_2512_22053.supNormOn_eq_zero_iff`,
  `Papers.arxiv_2512_22053.supNormOn_pos_iff`, `Papers.arxiv_2512_22053.supNormOn_add_le`,
  `Papers.arxiv_2512_22053.supNormOn_sub_le`,
  `Papers.arxiv_2512_22053.supNormOn_sub_supNormOn_le`,
  `Papers.arxiv_2512_22053.supNormOn_sub_comm`, `Papers.arxiv_2512_22053.supNormOn_neg`,
  `Papers.arxiv_2512_22053.supNormOn_smul`, `Papers.arxiv_2512_22053.supNormOn_congr`,
  `Papers.arxiv_2512_22053.supNormOn_mono_Icc`.
* `Papers.arxiv_2512_22053.l1NormOn`, `Papers.arxiv_2512_22053.l1NormOn_def`,
  `Papers.arxiv_2512_22053.l1NormOn_zero`, `Papers.arxiv_2512_22053.l1NormOn_self`,
  `Papers.arxiv_2512_22053.l1NormOn_nonneg`, `Papers.arxiv_2512_22053.l1NormOn_eq_zero_iff`,
  `Papers.arxiv_2512_22053.l1NormOn_eq_zero_iff_of_le`,
  `Papers.arxiv_2512_22053.l1NormOn_pos_iff`,
  `Papers.arxiv_2512_22053.l1NormOn_pos_iff_of_le`,
  `Papers.arxiv_2512_22053.l1NormOn_add_le`, `Papers.arxiv_2512_22053.l1NormOn_sub_le`,
  `Papers.arxiv_2512_22053.l1NormOn_sub_l1NormOn_le`,
  `Papers.arxiv_2512_22053.l1NormOn_sub_comm`, `Papers.arxiv_2512_22053.l1NormOn_neg`,
  `Papers.arxiv_2512_22053.l1NormOn_smul`, `Papers.arxiv_2512_22053.l1NormOn_congr`,
  `Papers.arxiv_2512_22053.l1NormOn_mono_of_norm_le`,
  `Papers.arxiv_2512_22053.l1NormOn_le_sub_mul_supNormOn`,
  `Papers.arxiv_2512_22053.l1NormOn_split`, `Papers.arxiv_2512_22053.l1NormOn_mono_Icc`.

## Source correspondence

* `main.tex` (`arXiv:2512.22053v1`, V. S. Shalgin):
  * Lines 126–129 (interval supremum norm $\|q\|_{a,b}$): `supNormOn` and its API.
  * Lines 221–224 (interval $L^1$ norm $\|q\|_{i,a,b}$): `l1NormOn` and its API.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2512_22053

section IntervalNorms

variable {E : Type*} [NormedAddCommGroup E]

/-- Interval supremum norm $\|q\|_{a,b} = \sup_{t \in [a,b]} \|q(t)\|$ on a closed interval. -/
@[nolint defsWithUnderscore]
noncomputable def supNormOn (a b : ℝ) (q : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖q t‖) '' Set.Icc a b)

/-- Definitional unfolding of `supNormOn`. -/
theorem supNormOn_def (a b : ℝ) (q : ℝ → E) :
    supNormOn a b q = sSup ((fun t ↦ ‖q t‖) '' Set.Icc a b) := by rfl

/-- Interval $L^1$ norm $\|q\|_{i,a,b} = \int_a^b \|q(t)\|\,dt$ on `[a, b]`. -/
@[nolint defsWithUnderscore]
noncomputable def l1NormOn (a b : ℝ) (q : ℝ → E) : ℝ :=
  ∫ t in a..b, ‖q t‖

/-- Definitional unfolding of `l1NormOn`. -/
theorem l1NormOn_def (a b : ℝ) (q : ℝ → E) :
    l1NormOn a b q = ∫ t in a..b, ‖q t‖ := by rfl

/-- The interval supremum norm of the zero function vanishes. -/
@[simp]
theorem supNormOn_zero (a b : ℝ) : supNormOn a b (0 : ℝ → E) = 0 := by
  rw [supNormOn_def]
  by_cases hne : (Set.Icc a b).Nonempty
  · have himg : (fun t : ℝ ↦ ‖(0 : ℝ → E) t‖) '' Set.Icc a b = {0} := by
      ext y
      simp only [Set.mem_image, Pi.zero_apply, norm_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨t, ht⟩ := hne; exact ⟨t, ht, rfl⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- On a singleton interval `[a, a]`, `supNormOn a a q` equals `‖q a‖`. -/
@[simp]
theorem supNormOn_self (a : ℝ) (q : ℝ → E) : supNormOn a a q = ‖q a‖ := by
  simp [supNormOn_def]

/-- Nonnegativity of `supNormOn` on any nonempty closed interval `[a, b]` (`a ≤ b`). -/
theorem supNormOn_nonneg {a b : ℝ} (hab : a ≤ b) (q : ℝ → E) : 0 ≤ supNormOn a b q := by
  rw [supNormOn_def]
  by_cases hbdd : BddAbove ((fun t ↦ ‖q t‖) '' Set.Icc a b)
  · exact (norm_nonneg (q a)).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hab)))
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise norm bound on `[a, b]` by `supNormOn` for continuous functions. -/
theorem norm_le_supNormOn {t a b : ℝ} {q : ℝ → E} (ht : t ∈ Set.Icc a b)
    (hq : ContinuousOn q (Set.Icc a b)) : ‖q t‖ ≤ supNormOn a b q := by
  rw [supNormOn_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hq.norm) (Set.mem_image_of_mem _ ht)

/-- Upper-bound characterization for `supNormOn` on `[a, b]` (`a ≤ b`) for continuous
functions. -/
theorem supNormOn_le_iff {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) (M : ℝ) :
    supNormOn a b q ≤ M ↔ ∀ t ∈ Set.Icc a b, ‖q t‖ ≤ M := by
  rw [supNormOn_def, csSup_le_iff (isCompact_Icc.bddAbove_image hq.norm)
    ((Set.nonempty_Icc.mpr hab).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Vanishing of `supNormOn` for a continuous function on `[a, b]` (`a ≤ b`) is equivalent to
vanishing pointwise on `[a, b]`. -/
theorem supNormOn_eq_zero_iff {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    supNormOn a b q = 0 ↔ ∀ t ∈ Set.Icc a b, q t = 0 := by
  refine ⟨fun h t ht ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)), fun h ↦ ?_⟩
  · exact (norm_le_supNormOn ht hq).trans h.le
  · exact le_antisymm ((supNormOn_le_iff hab hq 0).mpr fun t ht ↦ by simp [h t ht])
      (supNormOn_nonneg hab q)

/-- Strict positivity of `supNormOn` for a continuous function on `[a, b]` (`a ≤ b`) is
equivalent to nonvanishing at some point of `[a, b]`. -/
theorem supNormOn_pos_iff {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    0 < supNormOn a b q ↔ ∃ t ∈ Set.Icc a b, q t ≠ 0 := by
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    exact hpos.ne' ((supNormOn_eq_zero_iff hab hq).mpr hzero)
  · rintro ⟨t, ht, hqt⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hqt) (norm_le_supNormOn ht hq)

/-- Subadditivity of `supNormOn` for continuous functions on `[a, b]` (`a ≤ b`). -/
theorem supNormOn_add_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    supNormOn a b (q₁ + q₂) ≤ supNormOn a b q₁ + supNormOn a b q₂ := by
  rw [supNormOn_le_iff hab (hq₁.add hq₂)]
  intro t ht
  calc ‖(q₁ + q₂) t‖ = ‖q₁ t + q₂ t‖ := rfl
    _ ≤ ‖q₁ t‖ + ‖q₂ t‖ := norm_add_le (q₁ t) (q₂ t)
    _ ≤ supNormOn a b q₁ + supNormOn a b q₂ :=
        add_le_add (norm_le_supNormOn ht hq₁) (norm_le_supNormOn ht hq₂)

/-- Triangle inequality for differences under `supNormOn` on `[a, b]` (`a ≤ b`). -/
theorem supNormOn_sub_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    supNormOn a b (q₁ - q₂) ≤ supNormOn a b q₁ + supNormOn a b q₂ := by
  rw [supNormOn_le_iff hab (hq₁.sub hq₂)]
  intro t ht
  calc ‖(q₁ - q₂) t‖ = ‖q₁ t - q₂ t‖ := rfl
    _ ≤ ‖q₁ t‖ + ‖q₂ t‖ := norm_sub_le (q₁ t) (q₂ t)
    _ ≤ supNormOn a b q₁ + supNormOn a b q₂ :=
        add_le_add (norm_le_supNormOn ht hq₁) (norm_le_supNormOn ht hq₂)

/-- Reverse triangle inequality for `supNormOn` on `[a, b]` (`a ≤ b`). -/
theorem supNormOn_sub_supNormOn_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    supNormOn a b q₁ - supNormOn a b q₂ ≤ supNormOn a b (q₁ - q₂) := by
  have h : q₁ = (q₁ - q₂) + q₂ := by ext t; simp
  have hle := supNormOn_add_le hab (hq₁.sub hq₂) hq₂
  rw [← h] at hle
  linarith

/-- Symmetry of `supNormOn` under negation. -/
@[simp]
theorem supNormOn_neg (a b : ℝ) (q : ℝ → E) : supNormOn a b (-q) = supNormOn a b q := by
  simp [supNormOn_def]

/-- Symmetry of `supNormOn` on differences. -/
theorem supNormOn_sub_comm (a b : ℝ) (q₁ q₂ : ℝ → E) :
    supNormOn a b (q₁ - q₂) = supNormOn a b (q₂ - q₁) := by
  rw [← neg_sub q₂ q₁, supNormOn_neg]

/-- Congruence of `supNormOn` for functions agreeing on `[a, b]`. -/
theorem supNormOn_congr {a b : ℝ} {q₁ q₂ : ℝ → E} (h : ∀ t ∈ Set.Icc a b, q₁ t = q₂ t) :
    supNormOn a b q₁ = supNormOn a b q₂ := by
  simp only [supNormOn_def]
  congr 1
  exact Set.image_congr fun t ht ↦ by rw [h t ht]

/-- Homogeneity of `supNormOn` under scalar multiplication. -/
theorem supNormOn_smul [NormedSpace ℝ E] (a b c : ℝ) (q : ℝ → E) :
    supNormOn a b (c • q) = |c| * supNormOn a b q := by
  rw [supNormOn_def, supNormOn_def]
  have himg : (fun t ↦ ‖(c • q) t‖) '' Set.Icc a b =
      (fun x ↦ |c| * x) '' ((fun t ↦ ‖q t‖) '' Set.Icc a b) := by
    ext y
    simp only [Set.mem_image, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨‖q t‖, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [himg]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [abs_zero, zero_mul]
    by_cases hne : ((fun t ↦ ‖q t‖) '' Set.Icc a b).Nonempty
    · have himg0 : (fun _ : ℝ ↦ (0 : ℝ)) '' ((fun t ↦ ‖q t‖) '' Set.Icc a b) = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, rfl⟩
      rw [himg0, csSup_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  · have hc : 0 < |c| := abs_pos.mpr hc0
    set S := (fun t ↦ ‖q t‖) '' Set.Icc a b
    by_cases hne : S.Nonempty
    · by_cases hbdd : BddAbove S
      · obtain ⟨M, hM⟩ := hbdd
        have hbdd' : BddAbove ((fun x ↦ |c| * x) '' S) := by
          refine ⟨|c| * M, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (hM hx) hc.le
        refine le_antisymm ?_ ?_
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ hx) hc.le
        · rw [← le_div_iff₀' hc]
          refine csSup_le hne fun x hx ↦ ?_
          rw [le_div_iff₀' hc]
          exact le_csSup hbdd' ⟨x, hx, rfl⟩
      · have hbdd' : ¬ BddAbove ((fun x ↦ |c| * x) '' S) := by
          rintro ⟨M, hM⟩
          refine hbdd ⟨M / |c|, fun x hx ↦ ?_⟩
          rw [le_div_iff₀' hc]
          exact hM ⟨x, hx, rfl⟩
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty, mul_zero]

/-- Monotonicity of `supNormOn` with respect to closed subintervals `[c₁, c₂] ⊆ [a, b]`. -/
theorem supNormOn_mono_Icc {a b c₁ c₂ : ℝ} {q : ℝ → E}
    (hc₁ : a ≤ c₁) (hc : c₁ ≤ c₂) (hc₂ : c₂ ≤ b) (hq : ContinuousOn q (Set.Icc a b)) :
    supNormOn c₁ c₂ q ≤ supNormOn a b q := by
  rw [supNormOn_le_iff hc (hq.mono (Set.Icc_subset_Icc hc₁ hc₂))]
  exact fun t ht ↦ norm_le_supNormOn (Set.Icc_subset_Icc hc₁ hc₂ ht) hq

/-- The interval $L^1$ norm of the zero function vanishes. -/
@[simp]
theorem l1NormOn_zero (a b : ℝ) : l1NormOn a b (0 : ℝ → E) = 0 := by
  simp [l1NormOn_def]

/-- The interval $L^1$ norm on a degenerate interval `[a, a]` vanishes. -/
@[simp]
theorem l1NormOn_self (a : ℝ) (q : ℝ → E) : l1NormOn a a q = 0 := by
  simp [l1NormOn_def]

/-- Nonnegativity of `l1NormOn` on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_nonneg {a b : ℝ} (hab : a ≤ b) (q : ℝ → E) : 0 ≤ l1NormOn a b q := by
  rw [l1NormOn_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _

/-- Vanishing of `l1NormOn` for a continuous function on a nondegenerate closed interval
`[a, b]` (`a < b`) is equivalent to vanishing pointwise on `[a, b]`. -/
theorem l1NormOn_eq_zero_iff {a b : ℝ} {q : ℝ → E} (hab : a < b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    l1NormOn a b q = 0 ↔ ∀ t ∈ Set.Icc a b, q t = 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · by_contra hqt
    have hpos : 0 < l1NormOn a b q := by
      rw [l1NormOn_def]
      exact intervalIntegral.integral_pos hab hq.norm (fun _ _ ↦ norm_nonneg _)
        ⟨t, ht, norm_pos_iff.mpr hqt⟩
    exact hpos.ne' h
  · rw [l1NormOn_def,
      ← intervalIntegral.integral_zero (a := a) (b := b) (μ := MeasureTheory.volume)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    simp [h t ht]

/-- Vanishing of `l1NormOn` for a continuous function on `[a, b]` (`a ≤ b`), including the
degenerate endpoint case `a = b`. -/
theorem l1NormOn_eq_zero_iff_of_le {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    l1NormOn a b q = 0 ↔ a = b ∨ ∀ t ∈ Set.Icc a b, q t = 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · simp [hlt.ne, l1NormOn_eq_zero_iff hlt hq]

/-- Strict positivity of `l1NormOn` for a continuous function on `[a, b]` (`a < b`) is
equivalent to nonvanishing at some point of `[a, b]`. -/
theorem l1NormOn_pos_iff {a b : ℝ} {q : ℝ → E} (hab : a < b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    0 < l1NormOn a b q ↔ ∃ t ∈ Set.Icc a b, q t ≠ 0 := by
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    exact hpos.ne' ((l1NormOn_eq_zero_iff hab hq).mpr hzero)
  · rintro ⟨t, ht, hqt⟩
    rw [l1NormOn_def]
    exact intervalIntegral.integral_pos hab hq.norm (fun _ _ ↦ norm_nonneg _)
      ⟨t, ht, norm_pos_iff.mpr hqt⟩

/-- Strict positivity of `l1NormOn` for a continuous function on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_pos_iff_of_le {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    0 < l1NormOn a b q ↔ a < b ∧ ∃ t ∈ Set.Icc a b, q t ≠ 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · simp [hlt, l1NormOn_pos_iff hlt hq]

/-- Subadditivity of `l1NormOn` for continuous functions on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_add_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    l1NormOn a b (q₁ + q₂) ≤ l1NormOn a b q₁ + l1NormOn a b q₂ := by
  rw [l1NormOn_def, l1NormOn_def, l1NormOn_def,
    ← intervalIntegral.integral_add (hq₁.norm.intervalIntegrable_of_Icc hab)
      (hq₂.norm.intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab ((hq₁.add hq₂).norm.intervalIntegrable_of_Icc hab)
    ((hq₁.norm.add hq₂.norm).intervalIntegrable_of_Icc hab) fun t _ ↦ norm_add_le (q₁ t) (q₂ t)

/-- Triangle inequality for differences under `l1NormOn` on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_sub_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    l1NormOn a b (q₁ - q₂) ≤ l1NormOn a b q₁ + l1NormOn a b q₂ := by
  rw [l1NormOn_def, l1NormOn_def, l1NormOn_def,
    ← intervalIntegral.integral_add (hq₁.norm.intervalIntegrable_of_Icc hab)
      (hq₂.norm.intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab ((hq₁.sub hq₂).norm.intervalIntegrable_of_Icc hab)
    ((hq₁.norm.add hq₂.norm).intervalIntegrable_of_Icc hab) fun t _ ↦ norm_sub_le (q₁ t) (q₂ t)

/-- Reverse triangle inequality for `l1NormOn` on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_sub_l1NormOn_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b)) :
    l1NormOn a b q₁ - l1NormOn a b q₂ ≤ l1NormOn a b (q₁ - q₂) := by
  have h : q₁ = (q₁ - q₂) + q₂ := by ext t; simp
  have hle := l1NormOn_add_le hab (hq₁.sub hq₂) hq₂
  rw [← h] at hle
  linarith

/-- Symmetry of `l1NormOn` under negation. -/
@[simp]
theorem l1NormOn_neg (a b : ℝ) (q : ℝ → E) : l1NormOn a b (-q) = l1NormOn a b q := by
  simp [l1NormOn_def]

/-- Symmetry of `l1NormOn` on differences. -/
theorem l1NormOn_sub_comm (a b : ℝ) (q₁ q₂ : ℝ → E) :
    l1NormOn a b (q₁ - q₂) = l1NormOn a b (q₂ - q₁) := by
  rw [← neg_sub q₂ q₁, l1NormOn_neg]

/-- Congruence of `l1NormOn` for functions agreeing on `Set.uIcc a b`. -/
theorem l1NormOn_congr {a b : ℝ} {q₁ q₂ : ℝ → E} (h : ∀ t ∈ Set.uIcc a b, q₁ t = q₂ t) :
    l1NormOn a b q₁ = l1NormOn a b q₂ := by
  rw [l1NormOn_def, l1NormOn_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [h t ht]

/-- Homogeneity of `l1NormOn` under scalar multiplication. -/
theorem l1NormOn_smul [NormedSpace ℝ E] (a b c : ℝ) (q : ℝ → E) :
    l1NormOn a b (c • q) = |c| * l1NormOn a b q := by
  simp [l1NormOn_def, norm_smul, intervalIntegral.integral_const_mul]

/-- Pointwise norm monotonicity for `l1NormOn` on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_mono_of_norm_le {a b : ℝ} {q₁ q₂ : ℝ → E} (hab : a ≤ b)
    (hq₁ : ContinuousOn q₁ (Set.Icc a b)) (hq₂ : ContinuousOn q₂ (Set.Icc a b))
    (h : ∀ t ∈ Set.Icc a b, ‖q₁ t‖ ≤ ‖q₂ t‖) :
    l1NormOn a b q₁ ≤ l1NormOn a b q₂ := by
  rw [l1NormOn_def, l1NormOn_def]
  exact intervalIntegral.integral_mono_on hab (hq₁.norm.intervalIntegrable_of_Icc hab)
    (hq₂.norm.intervalIntegrable_of_Icc hab) h

/-- Bound of `l1NormOn` by interval length times `supNormOn` on `[a, b]` (`a ≤ b`). -/
theorem l1NormOn_le_sub_mul_supNormOn {a b : ℝ} {q : ℝ → E} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    l1NormOn a b q ≤ (b - a) * supNormOn a b q := by
  rw [l1NormOn_def]
  calc ∫ t in a..b, ‖q t‖
      ≤ ∫ _ in a..b, supNormOn a b q :=
        intervalIntegral.integral_mono_on hab (hq.norm.intervalIntegrable_of_Icc hab)
          intervalIntegrable_const fun _ ht ↦ norm_le_supNormOn ht hq
    _ = (b - a) * supNormOn a b q := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Additivity of `l1NormOn` at an intermediate point `c ∈ [a, b]`. -/
theorem l1NormOn_split {a b c : ℝ} {q : ℝ → E} (hc : c ∈ Set.Icc a b)
    (hq : ContinuousOn q (Set.Icc a b)) :
    l1NormOn a c q + l1NormOn c b q = l1NormOn a b q := by
  have hac : ContinuousOn q (Set.Icc a c) := hq.mono (Set.Icc_subset_Icc_right hc.2)
  have hcb : ContinuousOn q (Set.Icc c b) := hq.mono (Set.Icc_subset_Icc_left hc.1)
  exact intervalIntegral.integral_add_adjacent_intervals
    (hac.norm.intervalIntegrable_of_Icc hc.1) (hcb.norm.intervalIntegrable_of_Icc hc.2)

/-- Monotonicity of `l1NormOn` with respect to closed subintervals `[c₁, c₂] ⊆ [a, b]`. -/
theorem l1NormOn_mono_Icc {a b c₁ c₂ : ℝ} {q : ℝ → E}
    (hc₁ : a ≤ c₁) (hc : c₁ ≤ c₂) (hc₂ : c₂ ≤ b) (hq : ContinuousOn q (Set.Icc a b)) :
    l1NormOn c₁ c₂ q ≤ l1NormOn a b q := by
  rw [l1NormOn_def, l1NormOn_def]
  exact intervalIntegral.integral_mono_interval hc₁ hc hc₂
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hq.norm.intervalIntegrable_of_Icc (hc₁.trans (hc.trans hc₂)))

end IntervalNorms

end Papers.arxiv_2512_22053

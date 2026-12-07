module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05263.ModZeroArrays
public import Papers.arxiv_2208_05263.ModOneArrays
public import Papers.arxiv_2208_05263.ModThreeArrays
public import Papers.arxiv_2208_05263.ReferenceArrays
public import Papers.arxiv_2208_05263.ReferenceHoleFree

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Analytical Array Comparisons (Section III Remarks 1–3)

Formalizes the analytical uniform-degree-of-freedom (`uDOF` and `generalUDOF`) and co-array weight
comparisons between the proposed `(4r)`-, `(4r+1)`-, and `(4r+3)`-Type low-redundancy arrays and
the Table I baseline families in Remarks 1–3 of Shidong Zhang, Zhengchun Zhou, Guolong Cui, Xiaohu
Tang, and Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
Estimation" (`arXiv:2208.05263v1`).

## Main declarations

- `Papers.arxiv_2208_05263.prior4rR`, `prior4rK`, `card_sensorFinset_prior4r`,
  `modZeroK_sq_eq_prior4rK_sq`, `uDOF_linebarger4r_sub_new4r`, `weight_new4r_vs_linebarger4r`,
  `uDOF_dong4r_sub_new4r`, `weight_new4r_vs_dong4r`, `uDOF_and_weight_two_new4r_eq`,
  `uDOF_sna_and_misc_lt_new4rType1`, `tendsto_uDOF_new4rType1_div_max_sna_misc`,
  `weight_two_new4rType1_lt_misc`, `weight_two_new4rType1_lt_sna`,
  `tendsto_weight_two_div_new4rType1`, `tendsto_weight_two_div_misc`, `tendsto_weight_two_div_sna`:
  `(4r)`-Type analytical uDOF offsets, finite-`N` weight reductions, and asymptotic `4 / 3` uDOF
  and `1 / 3` vs. `1 / 2` `\omega(2)` density ratios.
- `Papers.arxiv_2208_05263.uDOF_new4r1_vs_prior`, `uDOF_new4r1_loss_le_two_of_ge_18`,
  `weights_new4r1Type2_type3_lt_prior`, `weights_new4r1Type1_vs_prior`,
  `weights_new4r1Type4_vs_prior`, `weights_new4r1Type5_lt_prior`,
  `uDOF_and_weight_two_new4r1_vs_sna_misc`, `tendsto_uDOF_new4r1_div_max_sna_misc`,
  `tendsto_weight_two_div_new4r1`: `(4r+1)`-Type uDOF and weight comparisons against
  `(4r+1)`-Type-93, `(4r+1)`-Type1-10, `(4r+1)`-Type2-10, SNA, and MISC.
- `Papers.arxiv_2208_05263.new4r3_vs_linebarger4r3`: `(4r+3)`-Type sensor-count, weight, and uDOF
  gap `6r + 4` comparison against `(4r+3)`-Type-93.
- `Papers.arxiv_2208_05263.generalUDOF_prior4r_sub_new4r`, `generalUDOF_new4r1_vs_prior`,
  `generalUDOF_new4r3_vs_linebarger4r3`, `generalUDOF_new4r_and_new4r1_vs_sna_misc`,
  `tendsto_generalUDOF_div_max_sna_misc`: central-ULA `generalUDOF` counterparts of all Remark 1–3
  uDOF offsets, strict inequalities, and asymptotic `4 / 3` ratios.

## Source correspondence

- Section III-A, Remark 1 (`Shidong_paper_arxiv_v3.tex`, lines 812–822):
  `uDOF_linebarger4r_sub_new4r`, `weight_new4r_vs_linebarger4r`, `uDOF_dong4r_sub_new4r`,
  `weight_new4r_vs_dong4r`, `uDOF_and_weight_two_new4r_eq`, `uDOF_sna_and_misc_lt_new4rType1`,
  `tendsto_uDOF_new4rType1_div_max_sna_misc`, `weight_two_new4rType1_lt_misc`,
  `weight_two_new4rType1_lt_sna`, `tendsto_weight_two_div_new4rType1`,
  `tendsto_weight_two_div_misc`, `tendsto_weight_two_div_sna`,
  `uDOF_and_weight_two_new4r1_vs_sna_misc`, `tendsto_uDOF_new4r1_div_max_sna_misc`,
  `tendsto_weight_two_div_new4r1`, `generalUDOF_prior4r_sub_new4r`,
  `generalUDOF_new4r_and_new4r1_vs_sna_misc`, `tendsto_generalUDOF_div_max_sna_misc`.
- Section III-B, Remark 2 (`Shidong_paper_arxiv_v3.tex`, lines 1009–1027):
  `uDOF_new4r1_vs_prior`, `uDOF_new4r1_loss_le_two_of_ge_18`, `generalUDOF_new4r1_vs_prior`,
  `weights_new4r1Type2_type3_lt_prior`, `weights_new4r1Type1_vs_prior`,
  `weights_new4r1Type4_vs_prior`, `weights_new4r1Type5_lt_prior`.
- Section III-C, Remark 3 (`Shidong_paper_arxiv_v3.tex`, lines 1134–1139):
  `new4r3_vs_linebarger4r3`, `generalUDOF_new4r3_vs_linebarger4r3`.

## Formalization Notes

- In `arXiv:2208.05263v1`, Remark 2, Item 1 (line 1012) states that `(4r+1)`-Type 1 decreases all of
  the first three weights relative to known `(4r+1)`-Type arrays; because `(4r+1)`-Type 1 has
  weights `(2r - 2, 2r - 3, 2r - 5)` for `r ≥ 5` (see `ModOneArrays`), it strictly decreases
  `\omega(1)` against all three prior `(4r+1)`-Type arrays and strictly decreases all three weights
  against `(4r+1)`-Type-93 and `(4r+1)`-Type2-10, while tying `(4r+1)`-Type1-10 on `\omega(2)` and
  `\omega(3)` (`weights_new4r1Type1_vs_prior`). Analogously, in Item 2 (line 1014, which writes
  `(4r)`-Type 4/5 for `(4r+1)`-Type 4/5), `(4r+1)`-Type 4 ties `(4r+1)`-Type1-10 on `\omega(3)`
  while strictly reducing the remaining weights (`weights_new4r1Type4_vs_prior`), and the strict
  weight inequalities for Types 1–5 require `r ≥ 5` due to the small-`r` transition terms in
  Theorem 4.
-/

public section
namespace Papers.arxiv_2208_05263

/-! ### Comparisons for `(4r)`-Type Arrays -/
/-- Quotient parameter `r = (N + 3) / 6` for prior-art `(4r)`-Type arrays (`N = 6r + k`). -/
def prior4rR (N : ℕ) : ℕ := (N + 3) / 6
theorem prior4rR_def (N : ℕ) : prior4rR N = (N + 3) / 6 := by rfl
/-- Remainder parameter `k = N - 6r ∈ [-3, 2]` for prior-art `(4r)`-Type arrays. -/
def prior4rK (N : ℕ) : ℤ := (N : ℤ) - 6 * (prior4rR N : ℤ)
theorem prior4rK_def (N : ℕ) : prior4rK N = (N : ℤ) - 6 * (prior4rR N : ℤ) := by rfl
/-- For `15 ≤ N`, the prior-art `(4r)`-Type quotient parameter satisfies `3 ≤ prior4rR N`. -/
theorem three_le_prior4rR {N : ℕ} (hN : 15 ≤ N) : 3 ≤ prior4rR N := by rw [prior4rR_def]; omega
/-- For every `N`, the prior-art `(4r)`-Type remainder satisfies `-3 ≤ prior4rK N ≤ 2`. -/
theorem prior4rK_bounds (N : ℕ) : -3 ≤ prior4rK N ∧ prior4rK N ≤ 2 := by
  rw [prior4rK_def, prior4rR_def]; omega
/-- Euclidean reconstruction `6 * prior4rR N + prior4rK N = N` for every sensor count `N`. -/
@[simp, grind =] theorem six_mul_prior4rR_add_prior4rK (N : ℕ) :
    6 * (prior4rR N : ℤ) + prior4rK N = (N : ℤ) := by rw [prior4rK_def]; ring
/-- For `15 ≤ N`, both `linebarger4rSpacings` and `dong4rSpacings` at `(prior4rR N, prior4rK N)`
have `N` sensors. -/
theorem card_sensorFinset_prior4r {N : ℕ} (hN : 15 ≤ N) :
    (sensorFinset (linebarger4rSpacings (prior4rR N) (prior4rK N))).card = N ∧
      (sensorFinset (dong4rSpacings (prior4rR N) (prior4rK N))).card = N := by
  have hr := three_le_prior4rR hN; have hk := (prior4rK_bounds N).1
  have h1 := card_sensorFinset_linebarger4r (r := prior4rR N) (by omega) hk
  have h2 := card_sensorFinset_dong4r hr hk; have h6 := six_mul_prior4rR_add_prior4rK N
  exact ⟨by omega, by omega⟩
/-- For every `N`, `(modZeroK N) ^ 2 = (prior4rK N) ^ 2` (including `N % 6 = 3` where
`modZeroK N = 3` and `prior4rK N = -3`) and `modZeroR N ≤ prior4rR N`. -/
theorem modZeroK_sq_eq_prior4rK_sq (N : ℕ) :
    modZeroK N ^ 2 = prior4rK N ^ 2 ∧ modZeroR N ≤ prior4rR N := by
  have h1 := six_mul_modZeroR_add_modZeroK N; have h2 := six_mul_prior4rR_add_prior4rK N
  obtain ⟨hm1, hm2⟩ := modZeroK_bounds N; obtain ⟨hp1, hp2⟩ := prior4rK_bounds N
  rcases (show (modZeroK N = prior4rK N ∧ modZeroR N = prior4rR N) ∨
      (modZeroK N = 3 ∧ prior4rK N = -3 ∧ prior4rR N = modZeroR N + 1) by omega) with
    ⟨hk, _⟩ | ⟨hk1, hk2, _⟩
  · exact ⟨by rw [hk], by omega⟩
  · exact ⟨by rw [hk1, hk2]; norm_num, by omega⟩
private lemma uDOF_prior_sub_new4r {N : ℕ} {P : List ℤ} {d : ℤ} (hN : 18 ≤ N)
    (hu_p : (uDOF (aperture P) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (prior4rK N : ℚ) ^ 2 - 9) / 3 + (d : ℚ)) :
    uDOF (aperture P) - uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) = d ∧
      uDOF (aperture P) - uDOF (aperture (new4rType2Spacings (modZeroR N) (modZeroK N))) = d ∧
      uDOF (aperture P) - uDOF (aperture (new4rType3Spacings (modZeroR N) (modZeroK N))) = d := by
  have hr := three_le_modZeroR (N := N) (by omega); have hk := (modZeroK_bounds N).1
  have hu_m := uDOF_new4rType1 hr hk (six_mul_modZeroR_add_modZeroK N).symm
  have hsq : (modZeroK N : ℚ) ^ 2 = (prior4rK N : ℚ) ^ 2 := by
    exact_mod_cast (modZeroK_sq_eq_prior4rK_sq N).1
  have h1 : uDOF (aperture P) -
      uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) = d := by
    exact_mod_cast (show (uDOF (aperture P) -
      uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℚ) = d by
        rw [hu_p, hu_m, hsq]; ring)
  exact ⟨h1, by rwa [aperture_new4rType2 hr hk, ← aperture_new4rType1 hr hk],
    by rwa [aperture_new4rType3 hr hk, ← aperture_new4rType1 hr hk]⟩
/-- For every `N ≥ 18`, Linebarger `(4r)`-Type-93 exceeds each of the three new `(4r)`-Type arrays
by `4` uniform degrees of freedom. -/
theorem uDOF_linebarger4r_sub_new4r {N : ℕ} (hN : 18 ≤ N) :
    let U_lb := uDOF (aperture (linebarger4rSpacings (prior4rR N) (prior4rK N)))
    U_lb - uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) = 4 ∧
      U_lb - uDOF (aperture (new4rType2Spacings (modZeroR N) (modZeroK N))) = 4 ∧
      U_lb - uDOF (aperture (new4rType3Spacings (modZeroR N) (modZeroK N))) = 4 := by
  have hr_p : 2 ≤ prior4rR N := le_trans (by decide) (three_le_prior4rR (by omega))
  exact uDOF_prior_sub_new4r hN (by
    rw [uDOF_linebarger4r hr_p (prior4rK_bounds N).1 (six_mul_prior4rR_add_prior4rK N).symm]; ring)
/-- For every `N ≥ 18`, `(4r)`-Type 1 strictly reduces `\omega(1)` (`1 < 2`) and `\omega(2)`
relative to Linebarger `(4r)`-Type-93, while `(4r)`-Types 2 and 3 strictly reduce `\omega(2)`. -/
theorem weight_new4r_vs_linebarger4r {N : ℕ} (hN : 18 ≤ N) :
    let S_lb := sensorFinset (linebarger4rSpacings (prior4rR N) (prior4rK N))
    weight (sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))) 1 < weight S_lb 1 ∧
      weight (sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))) 2 < weight S_lb 2 ∧
      weight (sensorFinset (new4rType2Spacings (modZeroR N) (modZeroK N))) 2 < weight S_lb 2 ∧
      weight (sensorFinset (new4rType3Spacings (modZeroR N) (modZeroK N))) 2 < weight S_lb 2 := by
  dsimp only; have hr_m := three_le_modZeroR (N := N) (by omega)
  have hr_p := three_le_prior4rR (N := N) (by omega); have hle := (modZeroK_sq_eq_prior4rK_sq N).2
  obtain ⟨hw_lb1, hw_lb2, _⟩ := weight_linebarger4r hr_p (prior4rK N)
  obtain ⟨hw1_1, hw1_2, _⟩ := weight_new4rType1 (k := modZeroK N) hr_m
  obtain ⟨_, hw2_2, _⟩ := weight_new4rType2 (k := modZeroK N) hr_m
  obtain ⟨_, hw3_2, _⟩ := weight_new4rType3 (k := modZeroK N) hr_m
  rw [hw_lb1, hw_lb2, hw1_1, hw1_2, hw2_2, hw3_2]; exact ⟨by omega, by omega, by omega, by omega⟩
/-- For every `N ≥ 18`, Dong `(4r)`-Type-10 exceeds each of the three new `(4r)`-Type arrays by `2`
uniform degrees of freedom. -/
theorem uDOF_dong4r_sub_new4r {N : ℕ} (hN : 18 ≤ N) :
    let U_dg := uDOF (aperture (dong4rSpacings (prior4rR N) (prior4rK N)))
    U_dg - uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) = 2 ∧
      U_dg - uDOF (aperture (new4rType2Spacings (modZeroR N) (modZeroK N))) = 2 ∧
      U_dg - uDOF (aperture (new4rType3Spacings (modZeroR N) (modZeroK N))) = 2 := by
  have hr_p := three_le_prior4rR (N := N) (by omega)
  exact uDOF_prior_sub_new4r hN (by
    rw [uDOF_dong4r hr_p (prior4rK_bounds N).1 (six_mul_prior4rR_add_prior4rK N).symm]; ring)
/-- For every `N ≥ 18`, all three new `(4r)`-Type arrays strictly reduce `\omega(1)` and `\omega(2)`
relative to Dong `(4r)`-Type-10. -/
theorem weight_new4r_vs_dong4r {N : ℕ} (hN : 18 ≤ N) :
    let S_dg := sensorFinset (dong4rSpacings (prior4rR N) (prior4rK N))
    ∀ D ∈ [new4rType1Spacings (modZeroR N) (modZeroK N),
        new4rType2Spacings (modZeroR N) (modZeroK N),
        new4rType3Spacings (modZeroR N) (modZeroK N)],
      weight (sensorFinset D) 1 < weight S_dg 1 ∧ weight (sensorFinset D) 2 < weight S_dg 2 := by
  dsimp only; have hr_m := three_le_modZeroR (N := N) (by omega)
  have hr_p := three_le_prior4rR (N := N) (by omega); have hle := (modZeroK_sq_eq_prior4rK_sq N).2
  obtain ⟨hw_dg1, hw_dg2, _⟩ := weight_dong4r hr_p (prior4rK N)
  obtain ⟨hw1_1, hw1_2, _⟩ := weight_new4rType1 (k := modZeroK N) hr_m
  obtain ⟨hw2_1, hw2_2, _⟩ := weight_new4rType2 (k := modZeroK N) hr_m
  obtain ⟨hw3_1, hw3_2, _⟩ := weight_new4rType3 (k := modZeroK N) hr_m
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro D (rfl | rfl | rfl) <;> rw [hw_dg1, hw_dg2]
  · rw [hw1_1, hw1_2]; exact ⟨by omega, by omega⟩
  · rw [hw2_1, hw2_2]; exact ⟨by omega, by omega⟩
  · rw [hw3_1, hw3_2]; exact ⟨by omega, by omega⟩
/-- For every `N ≥ 18`, `(4r)`-Type 1 achieves strictly more uDOFs than both MISC and SNA. -/
theorem uDOF_sna_and_misc_lt_new4rType1 {N : ℕ} (hN : 18 ≤ N) :
    miscNominalUDOF N < (uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℚ) ∧
      snaNominalUDOF N < (uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℚ) := by
  have hr := three_le_modZeroR (N := N) (by omega)
  obtain ⟨hk1, hk2⟩ := modZeroK_bounds N; rw [uDOF_new4rType1 hr hk1
    (six_mul_modZeroR_add_modZeroK N).symm]
  have hmisc_ub : miscNominalUDOF N ≤ (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 17 / 2 := by
    rw [miscNominalUDOF_def]; split_ifs <;> linarith
  have hsna_ub : snaNominalUDOF N ≤ (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 / 2 := by
    rw [snaNominalUDOF_def]; split_ifs <;> linarith
  have hk_sq : (modZeroK N : ℚ) ^ 2 ≤ 9 := by exact_mod_cast (show modZeroK N ^ 2 ≤ 9 by nlinarith)
  have hN_q : (18 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  refine ⟨?_, by nlinarith⟩
  rcases eq_or_lt_of_le hN with rfl | hN19
  · rw [miscNominalUDOF_def,
      show modZeroK 18 = 0 by have := six_mul_modZeroR_add_modZeroK 18; omega]; norm_num
  · have hN19_q : (19 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN19
    nlinarith
/-- Asymptotic `4 / 3` uDOF gain of `(4r)`-Type 1 over `max(uDOF_SNA, uDOF_MISC)` as `N → ∞`. -/
theorem tendsto_uDOF_new4rType1_div_max_sna_misc :
    Filter.Tendsto (fun N : ℕ ↦
      (uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℝ) /
        max (snaNominalUDOF N : ℝ) (miscNominalUDOF N : ℝ))
      Filter.atTop (nhds (4 / 3 : ℝ)) := by
  suffices hdiff : Filter.Tendsto (fun N : ℕ ↦ (4 / 3 : ℝ) -
      (uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℝ) /
        max (snaNominalUDOF N : ℝ) (miscNominalUDOF N : ℝ)) Filter.atTop (nhds 0) by
    simpa using (tendsto_const_nhds (x := (4 / 3 : ℝ))).sub hdiff
  have hb : ∀ N : ℕ, 18 ≤ N →
      let q : ℚ := (4 / 3 : ℚ) - (uDOF (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) :
        ℚ) / max (snaNominalUDOF N) (miscNominalUDOF N)
      (0 : ℚ) ≤ q ∧ q ≤ (10 : ℚ) / (N : ℚ) := fun N hN ↦ by
    dsimp only; obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
    have hu := uDOF_new4rType1 (three_le_modZeroR (N := N) (by omega)) hk1
      (six_mul_modZeroR_add_modZeroK N).symm
    have hNq : (18 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    have hk_sq : (modZeroK N : ℚ) ^ 2 ≤ 9 := by
      exact_mod_cast (show modZeroK N ^ 2 ≤ 9 by nlinarith)
    set D : ℚ := max (snaNominalUDOF N) (miscNominalUDOF N)
    have hD_lb : (N : ℚ) ^ 2 / 2 ≤ D := le_trans
      (by rw [snaNominalUDOF_def]; split_ifs <;> linarith) (le_max_left _ _)
    have hD_ub : D ≤ (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) := max_le
      (by rw [snaNominalUDOF_def]; split_ifs <;> linarith)
      (by rw [miscNominalUDOF_def]; split_ifs <;> linarith)
    have hD_pos : (0 : ℚ) < D := lt_of_lt_of_le (by positivity) hD_lb
    exact ⟨by rw [sub_nonneg, div_le_iff₀ hD_pos, hu]; nlinarith [sq_nonneg (modZeroK N : ℚ)],
      by rw [div_sub_div _ _ (by norm_num) (ne_of_gt hD_pos),
          div_le_div_iff₀ (by positivity) (by positivity), hu]; nlinarith⟩
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat 10)
  · simpa only [Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hb N hN).1
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hb N hN).2
/-- Strict reduction of `\omega(2)` for `(4r)`-Type 1 relative to MISC for every `N ≥ 18`. -/
theorem weight_two_new4rType1_lt_misc {N : ℕ} (hN : 18 ≤ N) :
    weight (sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))) 2 <
      weight (sensorFinset (miscSpacings N)) 2 := by
  have hr := three_le_modZeroR (N := N) (by omega)
  have h6 := six_mul_modZeroR_add_modZeroK N; obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
  rw [(weight_new4rType1 (k := modZeroK N) hr).2.1, (weight_misc (by omega : 12 ≤ N)).2.1]; omega
/-- Strict reduction of `\omega(2)` for `(4r)`-Type 1 relative to SNA whenever `(N / 2) % 2 = 1`
and `18 ≤ N`. -/
theorem weight_two_new4rType1_lt_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 18 ≤ N) :
    weight (sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))) 2 <
      weight (sensorFinset (snaSpacings N)) 2 := by
  have hr := three_le_modZeroR (N := N) (by omega)
  have h6 := six_mul_modZeroR_add_modZeroK N; obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
  rw [(weight_new4rType1 (k := modZeroK N) hr).2.1, (weight_sna hodd (by omega : 10 ≤ N)).2.1]
  omega
private lemma tendsto_nat_div_atTop {g : ℕ → ℕ} {a b N₀ C : ℕ} (hb : 0 < b) (hN₀ : 1 ≤ N₀)
    (hbound : ∀ N, N₀ ≤ N → b * g N ≤ a * N ∧ a * N ≤ b * g N + C) :
    Filter.Tendsto (fun N : ℕ ↦ (g N : ℝ) / (N : ℝ)) Filter.atTop (nhds ((a : ℝ) / (b : ℝ))) := by
  suffices hdiff : Filter.Tendsto
      (fun N : ℕ ↦ (a : ℝ) / (b : ℝ) - (g N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) by
    simpa using (tendsto_const_nhds (x := (a : ℝ) / (b : ℝ))).sub hdiff
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
  · have h1 : (b : ℝ) * (g N : ℝ) ≤ (a : ℝ) * (N : ℝ) := by exact_mod_cast (hbound N hN).1
    rw [sub_nonneg, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hbR]; linarith
  · have h2 : (a : ℝ) * (N : ℝ) ≤ (b : ℝ) * (g N : ℝ) + (C : ℝ) := by exact_mod_cast (hbound N hN).2
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hCb : (C : ℝ) ≤ (C : ℝ) * (b : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg C) h1R
    have hmul := mul_le_mul_of_nonneg_right
      (show (a : ℝ) * (N : ℝ) - (b : ℝ) * (g N : ℝ) ≤ (C : ℝ) * (b : ℝ) by linarith) hNR.le
    rw [div_sub_div _ _ (ne_of_gt hbR) (ne_of_gt hNR), div_le_div_iff₀ (mul_pos hbR hNR) hNR]
    linarith [show (C : ℝ) * (b : ℝ) * (N : ℝ) = (C : ℝ) * ((b : ℝ) * (N : ℝ)) by ring]
/-- Asymptotic lag-2 weight density `\omega(2) / N → 1 / 3` for `(4r)`-Type 1 as `N → ∞`. -/
theorem tendsto_weight_two_div_new4rType1 :
    Filter.Tendsto (fun N : ℕ ↦
      (weight (sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))) 2 : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
  simpa using tendsto_nat_div_atTop (a := 1) (b := 3) (N₀ := 18) (C := 9) (by decide) (by decide)
    fun N hN ↦ by
      have h6 := six_mul_modZeroR_add_modZeroK N; obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
      rw [(weight_new4rType1 (k := modZeroK N) (three_le_modZeroR (N := N) (by omega))).2.1]; omega
/-- Asymptotic lag-2 weight density `\omega(2) / N → 1 / 2` for the MISC array as `N → ∞`. -/
theorem tendsto_weight_two_div_misc :
    Filter.Tendsto (fun N : ℕ ↦ (weight (sensorFinset (miscSpacings N)) 2 : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  simpa using tendsto_nat_div_atTop (a := 1) (b := 2) (N₀ := 12) (C := 8) (by decide) (by decide)
    fun N hN ↦ by rw [(weight_misc hN).2.1]; omega
/-- Asymptotic lag-2 weight density `\omega(2) / N → 1 / 2` for the odd-`m` SNA along
`{N | (N / 2) % 2 = 1}` as `N → ∞`. -/
theorem tendsto_weight_two_div_sna :
    Filter.Tendsto (fun N : ℕ ↦ (weight (sensorFinset (snaSpacings N)) 2 : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal {N : ℕ | (N / 2) % 2 = 1}) (nhds (1 / 2 : ℝ)) := by
  have hcore : Filter.Tendsto (fun N : ℕ ↦ ((N / 2 - 1 : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa using tendsto_nat_div_atTop (a := 1) (b := 2) (N₀ := 10) (C := 4) (by decide) (by decide)
      fun N _ ↦ by omega
  refine (hcore.mono_left inf_le_left).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  exact Filter.eventually_atTop.mpr ⟨10, fun N hN hodd ↦ by rw [(weight_sna hodd hN).2.1]⟩

/-! ### Comparisons for `(4r+1)`-Type Arrays -/
/-- For `3 ≤ r` and `-1 ≤ k`, all five new `(4r+1)`-Type arrays match the uDOF of Dong
`(4r+1)`-Type2-10 and have `2` fewer uDOFs than Linebarger `(4r+1)`-Type-93 and Dong
`(4r+1)`-Type1-10. -/
theorem uDOF_new4r1_vs_prior {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -1 ≤ k) :
    ∀ D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
        new4r1Type4Spacings r k, new4r1Type5Spacings r k],
      uDOF (aperture D) = uDOF (aperture (dong4r1Type2Spacings r k)) ∧
        uDOF (aperture (linebarger4r1Spacings r k)) - uDOF (aperture D) = 2 ∧
        uDOF (aperture (dong4r1Type1Spacings r k)) - uDOF (aperture D) = 2 := by
  intro D hD; have hap := (card_and_aperture_new4r1Spacings (by omega : 2 ≤ r) hk D hD).2
  rw [uDOF_def, uDOF_def, uDOF_def, uDOF_def, hap, aperture_linebarger4r1 (by omega) hk,
    aperture_dong4r1Type1 (by omega) hk, aperture_dong4r1Type2 (by omega) hk]
  exact ⟨rfl, by ring, by ring⟩
/-- For every `N ≥ 18`, each of the five new `(4r+1)`-Type arrays has at most `2` fewer uDOFs than
every prior `(4r+1)`-Type array (`linebarger4r1`, `dong4r1Type1`, and `dong4r1Type2`). -/
theorem uDOF_new4r1_loss_le_two_of_ge_18 {N : ℕ} (hN : 18 ≤ N) :
    ∀ f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
        new4r1Type5Spacings],
      ∀ g ∈ [linebarger4r1Spacings, dong4r1Type1Spacings, dong4r1Type2Spacings],
        uDOF (aperture (f (modOneR N) (modOneK N))) ≤
            uDOF (aperture (g (modOneR N) (modOneK N))) ∧
          uDOF (aperture (g (modOneR N) (modOneK N))) -
            uDOF (aperture (f (modOneR N) (modOneK N))) ≤ 2 := by
  obtain ⟨h6, hk1, hk2⟩ := modOneK_bounds N; have hr : 3 ≤ modOneR N := by omega
  intro f hf g hg
  obtain ⟨_, _, _⟩ := uDOF_new4r1_vs_prior hr hk1 (f (modOneR N) (modOneK N))
    (by simpa only [List.map_cons, List.map_nil] using
      List.mem_map_of_mem (f := fun h ↦ h (modOneR N) (modOneK N)) hf)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
private lemma prior4r1_weights {r : ℕ} (hr : 4 ≤ r) (k : ℤ) {P : List ℤ}
    (hP : P ∈ [linebarger4r1Spacings r k, dong4r1Type1Spacings r k, dong4r1Type2Spacings r k]) :
    weight (sensorFinset P) 1 = 2 * r ∧ 2 * r - 3 ≤ weight (sensorFinset P) 2 ∧
      2 * r - 5 ≤ weight (sensorFinset P) 3 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP; rcases hP with rfl | rfl | rfl
  · obtain ⟨w1, w2, w3⟩ := weight_linebarger4r1 hr k; exact ⟨w1, by omega, by omega⟩
  · obtain ⟨w1, w2, w3⟩ := weight_dong4r1Type1 (r := r) (by omega) k; exact ⟨w1, by omega, by omega⟩
  · obtain ⟨w1, w2, w3⟩ := weight_dong4r1Type2 hr k; exact ⟨w1, by omega, by omega⟩
/-- For `5 ≤ r`, `(4r+1)`-Types 2 and 3 strictly reduce `\omega(1), \omega(2), \omega(3)` relative
to `linebarger4r1`, `dong4r1Type1`, and `dong4r1Type2`. -/
theorem weights_new4r1Type2_type3_lt_prior {r : ℕ} (hr : 5 ≤ r) (k : ℤ) :
    ∀ D ∈ [new4r1Type2Spacings r k, new4r1Type3Spacings r k],
      ∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type1Spacings r k, dong4r1Type2Spacings r k],
        ∀ m ∈ ([1, 2, 3] : List ℤ), weight (sensorFinset D) m < weight (sensorFinset P) m := by
  intro D hD P hP m hm; obtain ⟨hp1, hp2, hp3⟩ := prior4r1_weights (r := r) (by omega) k hP
  have h2 := weights_new4r1Type2 hr k; have h3 := weights_new4r1Type3 (r := r) (by omega) k
  simp only [Prod.mk.injEq] at h2 h3; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hD hm
  rcases hD with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> omega
/-- For `5 ≤ r`, `(4r+1)`-Type 1 strictly reduces `\omega(1)` relative to all three prior
`(4r+1)`-Type arrays, strictly reduces `\omega(1), \omega(2), \omega(3)` relative to
`linebarger4r1` and `dong4r1Type2`, and ties `dong4r1Type1` on `\omega(2) = 2r - 3` and
`\omega(3) = 2r - 5`. -/
theorem weights_new4r1Type1_vs_prior {r : ℕ} (hr : 5 ≤ r) (k : ℤ) :
    let S₁ := sensorFinset (new4r1Type1Spacings r k)
    (∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type1Spacings r k, dong4r1Type2Spacings r k],
        weight S₁ 1 < weight (sensorFinset P) 1) ∧
      (∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type2Spacings r k],
        ∀ m ∈ ([1, 2, 3] : List ℤ), weight S₁ m < weight (sensorFinset P) m) ∧
      weight S₁ 2 = weight (sensorFinset (dong4r1Type1Spacings r k)) 2 ∧
      weight S₁ 3 = weight (sensorFinset (dong4r1Type1Spacings r k)) 3 := by
  dsimp only; have h1 := weights_new4r1Type1 hr k; simp only [Prod.mk.injEq] at h1
  obtain ⟨hlb1, hlb2, hlb3⟩ := weight_linebarger4r1 (r := r) (by omega) k
  obtain ⟨_, hd1_2, hd1_3⟩ := weight_dong4r1Type1 (r := r) (by omega) k
  obtain ⟨hd2_1, hd2_2, hd2_3⟩ := weight_dong4r1Type2 (r := r) (by omega) k
  refine ⟨fun P hP ↦ ?_, fun P hP m hm ↦ ?_, by omega, by omega⟩
  · have hp := (prior4r1_weights (r := r) (by omega) k hP).1; omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP hm
    rcases hP with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> omega
/-- For `5 ≤ r`, `(4r+1)`-Type 4 strictly reduces `\omega(1)` and `\omega(2)` relative to all three
prior `(4r+1)`-Type arrays, strictly reduces `\omega(1), \omega(2), \omega(3)` relative to
`linebarger4r1` and `dong4r1Type2`, and ties `dong4r1Type1` on `\omega(3) = 2r - 5`. -/
theorem weights_new4r1Type4_vs_prior {r : ℕ} (hr : 5 ≤ r) (k : ℤ) :
    let S₄ := sensorFinset (new4r1Type4Spacings r k)
    (∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type1Spacings r k, dong4r1Type2Spacings r k],
        weight S₄ 1 < weight (sensorFinset P) 1 ∧ weight S₄ 2 < weight (sensorFinset P) 2) ∧
      (∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type2Spacings r k],
        ∀ m ∈ ([1, 2, 3] : List ℤ), weight S₄ m < weight (sensorFinset P) m) ∧
      weight S₄ 3 = weight (sensorFinset (dong4r1Type1Spacings r k)) 3 := by
  dsimp only; have h4 := weights_new4r1Type4 (r := r) (by omega) k; simp only [Prod.mk.injEq] at h4
  obtain ⟨hlb1, hlb2, hlb3⟩ := weight_linebarger4r1 (r := r) (by omega) k
  obtain ⟨_, _, hd1_3⟩ := weight_dong4r1Type1 (r := r) (by omega) k
  obtain ⟨hd2_1, hd2_2, hd2_3⟩ := weight_dong4r1Type2 (r := r) (by omega) k
  refine ⟨fun P hP ↦ ?_, fun P hP m hm ↦ ?_, by omega⟩
  · obtain ⟨hp1, hp2, _⟩ := prior4r1_weights (r := r) (by omega) k hP; exact ⟨by omega, by omega⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP hm
    rcases hP with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> omega
/-- For `5 ≤ r`, `(4r+1)`-Type 5 strictly reduces `\omega(1), \omega(2), \omega(3)` relative to
`linebarger4r1`, `dong4r1Type1`, and `dong4r1Type2`. -/
theorem weights_new4r1Type5_lt_prior {r : ℕ} (hr : 5 ≤ r) (k : ℤ) :
    ∀ P ∈ [linebarger4r1Spacings r k, dong4r1Type1Spacings r k, dong4r1Type2Spacings r k],
      ∀ m ∈ ([1, 2, 3] : List ℤ),
        weight (sensorFinset (new4r1Type5Spacings r k)) m < weight (sensorFinset P) m := by
  intro P hP m hm; obtain ⟨hp1, hp2, hp3⟩ := prior4r1_weights (r := r) (by omega) k hP
  have h5 := weights_new4r1Type5 (r := r) (by omega) k; simp only [Prod.mk.injEq] at h5
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> omega
private lemma uDOF_new4r1_eq {N : ℕ} (hN : 18 ≤ N) {f : ℕ → ℤ → List ℤ}
    (hf : f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings,
      new4r1Type4Spacings, new4r1Type5Spacings]) :
    (uDOF (aperture (f (modOneR N) (modOneK N))) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (modOneK N : ℚ) ^ 2 + 6 * (modOneK N : ℚ) - 9) / 3 := by
  obtain ⟨h6, hk1, _⟩ := modOneK_bounds N; have hr : 3 ≤ modOneR N := by rw [modOneR_def]; omega
  have hmem : f (modOneR N) (modOneK N) ∈ [new4r1Type1Spacings (modOneR N) (modOneK N),
      new4r1Type2Spacings (modOneR N) (modOneK N), new4r1Type3Spacings (modOneR N) (modOneK N),
      new4r1Type4Spacings (modOneR N) (modOneK N), new4r1Type5Spacings (modOneR N) (modOneK N)] :=
    by simpa only [List.map_cons, List.map_nil] using
      List.mem_map_of_mem (f := fun h ↦ h (modOneR N) (modOneK N)) hf
  rw [(uDOF_new4r1_vs_prior hr hk1 _ hmem).1, uDOF_dong4r1Type2 (by omega) hk1 h6.symm]
private lemma weight_two_new4r1_le {N : ℕ} (hN : 18 ≤ N) {f : ℕ → ℤ → List ℤ}
    (hf : f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings,
      new4r1Type4Spacings, new4r1Type5Spacings]) :
    weight (sensorFinset (f (modOneR N) (modOneK N))) 2 ≤
      if modOneR N = 3 then 4 else 2 * modOneR N - 3 := by
  have hr3 : 3 ≤ modOneR N := by rw [modOneR_def]; omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  by_cases heq3 : modOneR N = 3
  · have hs := weights_new4r1_small (modOneK N)
    have h4 := weights_new4r1Type4 (r := 3) (by decide) (modOneK N)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at hs h4
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp only [heq3, ↓reduceIte] <;> omega
  · simp only [heq3, ↓reduceIte]
    by_cases heq4 : modOneR N = 4
    · have hs := weights_new4r1_small (modOneK N)
      have h3 := weights_new4r1Type3 (r := 4) (by decide) (modOneK N)
      have h4 := weights_new4r1Type4 (r := 4) (by decide) (modOneK N)
      have h5 := weights_new4r1Type5 (r := 4) (by decide) (modOneK N)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
        Prod.mk.injEq] at hs h3 h4 h5
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> rw [heq4] <;> omega
    · have hr5 : 5 ≤ modOneR N := by omega
      have h1 := weights_new4r1Type1 hr5 (modOneK N)
      have h2 := weights_new4r1Type2 hr5 (modOneK N)
      have h3 := weights_new4r1Type3 (r := modOneR N) (by omega) (modOneK N)
      have h4 := weights_new4r1Type4 (r := modOneR N) (by omega) (modOneK N)
      have h5 := weights_new4r1Type5 (r := modOneR N) (by omega) (modOneK N)
      simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> omega
/-- For every `N ≥ 18`, all five proposed `(4r+1)`-Type families achieve strictly more uDOFs than
both MISC and SNA and strictly smaller `\omega(2)` than MISC (and than SNA whenever
`\lfloor N / 2 \rfloor` is odd). -/
theorem uDOF_and_weight_two_new4r1_vs_sna_misc {N : ℕ} (hN : 18 ≤ N) :
    ∀ f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
        new4r1Type5Spacings],
      miscNominalUDOF N < (uDOF (aperture (f (modOneR N) (modOneK N))) : ℚ) ∧
        snaNominalUDOF N < (uDOF (aperture (f (modOneR N) (modOneK N))) : ℚ) ∧
        weight (sensorFinset (f (modOneR N) (modOneK N))) 2 <
          weight (sensorFinset (miscSpacings N)) 2 ∧
        ((N / 2) % 2 = 1 →
          weight (sensorFinset (f (modOneR N) (modOneK N))) 2 <
            weight (sensorFinset (snaSpacings N)) 2) := by
  intro f hf; obtain ⟨h6, hk1, hk2⟩ := modOneK_bounds N
  have hrdef := modOneR_def N; have hw := weight_two_new4r1_le hN hf
  rw [uDOF_new4r1_eq hN hf]
  have hmisc_ub : miscNominalUDOF N ≤ (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 17 / 2 := by
    rw [miscNominalUDOF_def]; split_ifs <;> linarith
  have hsna_ub : snaNominalUDOF N ≤ (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 / 2 := by
    rw [snaNominalUDOF_def]; split_ifs <;> linarith
  have hk_ub : 2 * (modOneK N : ℚ) ^ 2 - 6 * (modOneK N : ℚ) ≤ 8 := by
    exact_mod_cast (show 2 * modOneK N ^ 2 - 6 * modOneK N ≤ 8 by nlinarith)
  have hN_q : (18 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  refine ⟨?_, by nlinarith, ?_, fun hodd ↦ ?_⟩
  · rcases eq_or_lt_of_le hN with rfl | hN19
    · rw [miscNominalUDOF_def, show modOneK 18 = 0 by omega]; norm_num
    · have hN19_q : (19 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN19
      nlinarith
  · rw [(weight_misc (by omega : 12 ≤ N)).2.1]; split_ifs at hw <;> omega
  · rw [(weight_sna hodd (by omega : 10 ≤ N)).2.1]; split_ifs at hw <;> omega
/-- Asymptotic `4 / 3` uDOF gain of all five `(4r+1)`-Type families over
`max(uDOF_SNA, uDOF_MISC)` as `N → ∞`. -/
theorem tendsto_uDOF_new4r1_div_max_sna_misc :
    ∀ f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
        new4r1Type5Spacings],
      Filter.Tendsto (fun N : ℕ ↦
        (uDOF (aperture (f (modOneR N) (modOneK N))) : ℝ) /
          max (snaNominalUDOF N : ℝ) (miscNominalUDOF N : ℝ))
        Filter.atTop (nhds (4 / 3 : ℝ)) := by
  intro f hf
  suffices hdiff : Filter.Tendsto (fun N : ℕ ↦ (4 / 3 : ℝ) -
      (uDOF (aperture (f (modOneR N) (modOneK N))) : ℝ) /
        max (snaNominalUDOF N : ℝ) (miscNominalUDOF N : ℝ)) Filter.atTop (nhds 0) by
    simpa using (tendsto_const_nhds (x := (4 / 3 : ℝ))).sub hdiff
  have hb : ∀ N : ℕ, 18 ≤ N →
      let q : ℚ := (4 / 3 : ℚ) - (uDOF (aperture (f (modOneR N) (modOneK N))) : ℚ) /
        max (snaNominalUDOF N) (miscNominalUDOF N)
      (0 : ℚ) ≤ q ∧ q ≤ (10 : ℚ) / (N : ℚ) := fun N hN ↦ by
    dsimp only; obtain ⟨_, hk1, hk2⟩ := modOneK_bounds N
    have hu := uDOF_new4r1_eq hN hf
    have hNq : (18 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    have hk_ub : 2 * (modOneK N : ℚ) ^ 2 - 6 * (modOneK N : ℚ) ≤ 8 := by
      exact_mod_cast (show 2 * modOneK N ^ 2 - 6 * modOneK N ≤ 8 by nlinarith)
    set D : ℚ := max (snaNominalUDOF N) (miscNominalUDOF N)
    have hD_lb : (N : ℚ) ^ 2 / 2 ≤ D := le_trans
      (by rw [snaNominalUDOF_def]; split_ifs <;> linarith) (le_max_left _ _)
    have hD_ub : D ≤ (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) := max_le
      (by rw [snaNominalUDOF_def]; split_ifs <;> linarith)
      (by rw [miscNominalUDOF_def]; split_ifs <;> linarith)
    have hD_pos : (0 : ℚ) < D := lt_of_lt_of_le (by positivity) hD_lb
    exact ⟨by rw [sub_nonneg, div_le_iff₀ hD_pos, hu]
              nlinarith [sq_nonneg (2 * (modOneK N : ℚ) - 3)],
      by rw [div_sub_div _ _ (by norm_num) (ne_of_gt hD_pos),
          div_le_div_iff₀ (by positivity) (by positivity), hu]; nlinarith⟩
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat 10)
  · simpa only [Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hb N hN).1
  · simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_max, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hb N hN).2
/-- Asymptotic lag-2 weight density `\omega(2) / N → 1 / 3` for all five `(4r+1)`-Type families
as `N → ∞`. -/
theorem tendsto_weight_two_div_new4r1 :
    ∀ f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
        new4r1Type5Spacings],
      Filter.Tendsto (fun N : ℕ ↦
        (weight (sensorFinset (f (modOneR N) (modOneK N))) 2 : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / 3 : ℝ)) := by
  intro f hf
  simpa using tendsto_nat_div_atTop (a := 1) (b := 3) (N₀ := 29) (C := 16) (by decide) (by decide)
    fun N hN ↦ by
      obtain ⟨h6, hk1, hk2⟩ := modOneK_bounds N
      have hr5 : 5 ≤ modOneR N := by rw [modOneR_def]; omega
      have h1 := weights_new4r1Type1 hr5 (modOneK N)
      have h2 := weights_new4r1Type2 hr5 (modOneK N)
      have h3 := weights_new4r1Type3 (r := modOneR N) (by omega) (modOneK N)
      have h4 := weights_new4r1Type4 (r := modOneR N) (by omega) (modOneK N)
      have h5 := weights_new4r1Type5 (r := modOneR N) (by omega) (modOneK N)
      simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Comparisons for `(4r+3)`-Type Arrays -/
/-- For `3 ≤ r` and `2 ≤ k`, both new `(4r+3)`-Type arrays have the same sensor count and the exact
same first three weights `(2r, 2r - 2, 2r - 4)` as `linebarger4r3Spacings r k` while having
strictly smaller uniform degrees of freedom (by `6r + 4`). -/
theorem new4r3_vs_linebarger4r3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ∀ D ∈ [new4r3Type1Spacings r k, new4r3Type2Spacings r k],
      (sensorFinset D).card = (sensorFinset (linebarger4r3Spacings r k)).card ∧
        (∀ m ∈ ([1, 2, 3] : List ℤ),
          weight (sensorFinset D) m = weight (sensorFinset (linebarger4r3Spacings r k)) m) ∧
        uDOF (aperture D) < uDOF (aperture (linebarger4r3Spacings r k)) ∧
        uDOF (aperture (linebarger4r3Spacings r k)) - uDOF (aperture D) = 6 * (r : ℤ) + 4 := by
  have hc_lb := card_sensorFinset_linebarger4r3 (r := r) (k := k) (by omega) (by omega)
  have hap_lb := aperture_linebarger4r3 (r := r) (k := k) (by omega) (by omega)
  obtain ⟨wlb1, wlb2, wlb3⟩ := weight_linebarger4r3 hr k; intro D hD
  have ⟨hc, hap, w1, w2, w3⟩ : ((sensorFinset D).card : ℤ) = 6 * (r : ℤ) + k ∧
      aperture D = 12 * (r : ℤ) ^ 2 + 4 * r * k - r + 3 * k - 8 ∧
      weight (sensorFinset D) 1 = 2 * r ∧ weight (sensorFinset D) 2 = 2 * r - 2 ∧
      weight (sensorFinset D) 3 = 2 * r - 4 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hD; rcases hD with rfl | rfl
    · exact ⟨card_sensorFinset_new4r3Type1 (r := r) (by omega) hk,
        aperture_new4r3Type1 (r := r) (by omega) hk, weight_new4r3Type1 hr k⟩
    · exact ⟨card_sensorFinset_new4r3Type2 (r := r) (by omega) hk,
        aperture_new4r3Type2 (r := r) (by omega) hk, weight_new4r3Type2 hr k⟩
  refine ⟨by omega, fun m hm ↦ ?_, by rw [uDOF_def, uDOF_def, hap, hap_lb]; omega,
    by rw [uDOF_def, uDOF_def, hap, hap_lb]; ring⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> omega
/-- All three proposed `(4r)`-Type families share the exact same `uDOF`, `generalUDOF`, and lag-2
co-array weight `\omega(2) = 2r - 2` whenever `3 ≤ r` and `-2 ≤ k`. -/
theorem uDOF_and_weight_two_new4r_eq {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    uDOF (aperture (new4rType2Spacings r k)) = uDOF (aperture (new4rType1Spacings r k)) ∧
      uDOF (aperture (new4rType3Spacings r k)) = uDOF (aperture (new4rType1Spacings r k)) ∧
      generalUDOF (sensorFinset (new4rType2Spacings r k)) =
        generalUDOF (sensorFinset (new4rType1Spacings r k)) ∧
      generalUDOF (sensorFinset (new4rType3Spacings r k)) =
        generalUDOF (sensorFinset (new4rType1Spacings r k)) ∧
      weight (sensorFinset (new4rType2Spacings r k)) 2 =
        weight (sensorFinset (new4rType1Spacings r k)) 2 ∧
      weight (sensorFinset (new4rType3Spacings r k)) 2 =
        weight (sensorFinset (new4rType1Spacings r k)) 2 := by
  have hap1 := aperture_new4rType1 hr hk
  have hap2 := aperture_new4rType2 hr hk
  have hap3 := aperture_new4rType3 hr hk
  rw [generalUDOF_new4rType1 hr hk, generalUDOF_new4rType2 hr hk, generalUDOF_new4rType3 hr hk,
    (weight_new4rType1 (k := k) hr).2.1, (weight_new4rType2 (k := k) hr).2.1,
    (weight_new4rType3 (k := k) hr).2.1, hap1, hap2, hap3]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Central-ULA `generalUDOF` Comparisons Across All Families -/
private lemma generalUDOF_new4r1_eq_uDOF {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -1 ≤ k) {D : List ℤ}
    (hD : D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
      new4r1Type4Spacings r k, new4r1Type5Spacings r k]) :
    generalUDOF (sensorFinset D) = uDOF (aperture D) := by
  have hap := (card_and_aperture_new4r1Spacings (by omega : 2 ≤ r) hk D hD).2
  have hL : (0 : ℤ) ≤ 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2 := by nlinarith
  rw [hap]; refine generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset D⟩ ?_ hL
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl
  exacts [isHoleFree_new4r1Type1 (by omega) hk, isHoleFree_new4r1Type2 (by omega) hk,
    isHoleFree_new4r1Type3 (by omega) hk, isHoleFree_new4r1Type4 hr hk,
    isHoleFree_new4r1Type5 (by omega) hk]
/-- Central-ULA `generalUDOF` counterpart of `uDOF_linebarger4r_sub_new4r` and
`uDOF_dong4r_sub_new4r`: for every `N ≥ 18`, Linebarger `(4r)`-Type-93 exceeds each proposed
`(4r)`-Type array by `4` central-ULA uDOFs, and Dong `(4r)`-Type-10 exceeds each by `2`. -/
theorem generalUDOF_prior4r_sub_new4r {N : ℕ} (hN : 18 ≤ N) :
    let G_lb := generalUDOF (sensorFinset (linebarger4rSpacings (prior4rR N) (prior4rK N)))
    let G_dg := generalUDOF (sensorFinset (dong4rSpacings (prior4rR N) (prior4rK N)))
    ∀ D ∈ [new4rType1Spacings (modZeroR N) (modZeroK N),
        new4rType2Spacings (modZeroR N) (modZeroK N),
        new4rType3Spacings (modZeroR N) (modZeroK N)],
      G_lb - generalUDOF (sensorFinset D) = 4 ∧ G_dg - generalUDOF (sensorFinset D) = 2 := by
  have hr_m := three_le_modZeroR (N := N) (by omega); have hk_m := (modZeroK_bounds N).1
  have hr_p := three_le_prior4rR (N := N) (by omega); have hk_p := (prior4rK_bounds N).1
  have hN_p := (six_mul_prior4rR_add_prior4rK N).symm
  obtain ⟨hlb1, hlb2, hlb3⟩ := uDOF_linebarger4r_sub_new4r hN
  obtain ⟨hdg1, hdg2, hdg3⟩ := uDOF_dong4r_sub_new4r hN
  dsimp only; rw [(generalUDOF_linebarger4r (by omega) hk_p hN_p).1,
    (generalUDOF_dong4r hr_p hk_p hN_p).1]
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro D (rfl | rfl | rfl)
  · rw [generalUDOF_new4rType1 hr_m hk_m]; exact ⟨hlb1, hdg1⟩
  · rw [generalUDOF_new4rType2 hr_m hk_m]; exact ⟨hlb2, hdg2⟩
  · rw [generalUDOF_new4rType3 hr_m hk_m]; exact ⟨hlb3, hdg3⟩
/-- Central-ULA `generalUDOF` counterpart of `uDOF_new4r1_vs_prior` (`3 ≤ r`, `-1 ≤ k`). -/
theorem generalUDOF_new4r1_vs_prior {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -1 ≤ k) :
    ∀ D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
        new4r1Type4Spacings r k, new4r1Type5Spacings r k],
      generalUDOF (sensorFinset D) = generalUDOF (sensorFinset (dong4r1Type2Spacings r k)) ∧
        generalUDOF (sensorFinset (linebarger4r1Spacings r k)) -
          generalUDOF (sensorFinset D) = 2 ∧
        generalUDOF (sensorFinset (dong4r1Type1Spacings r k)) -
          generalUDOF (sensorFinset D) = 2 := by
  have hN : ((6 * (r : ℤ) + k).toNat : ℤ) = 6 * (r : ℤ) + k := Int.toNat_of_nonneg (by omega)
  intro D hD; rw [generalUDOF_new4r1_eq_uDOF hr hk hD,
    (generalUDOF_dong4r1Type2 (by omega) hk hN).1,
    (generalUDOF_linebarger4r1 (by omega) hk hN).1,
    (generalUDOF_dong4r1Type1 (by omega) hk hN).1]
  exact uDOF_new4r1_vs_prior hr hk D hD
/-- Central-ULA `generalUDOF` counterpart of `new4r3_vs_linebarger4r3` (`3 ≤ r`, `2 ≤ k`). -/
theorem generalUDOF_new4r3_vs_linebarger4r3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ∀ D ∈ [new4r3Type1Spacings r k, new4r3Type2Spacings r k],
      generalUDOF (sensorFinset D) < generalUDOF (sensorFinset (linebarger4r3Spacings r k)) ∧
        generalUDOF (sensorFinset (linebarger4r3Spacings r k)) -
          generalUDOF (sensorFinset D) = 6 * (r : ℤ) + 4 := by
  have hN : ((6 * (r : ℤ) + k).toNat : ℤ) = 6 * (r : ℤ) + k := Int.toNat_of_nonneg (by omega)
  intro D hD; obtain ⟨_, _, hlt, hsub⟩ := new4r3_vs_linebarger4r3 hr hk D hD
  have hgD : generalUDOF (sensorFinset D) = uDOF (aperture D) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hD; rcases hD with rfl | rfl
    · exact (uDOF_new4r3Type1 (by omega) hk hN).2
    · exact (uDOF_new4r3Type2 (by omega) hk hN).2
  rw [hgD, (uDOF_linebarger4r3 (by omega) (by omega) hN).2]; exact ⟨hlt, hsub⟩
/-- For every `N ≥ 18`, `(4r)`-Type 1 and all five `(4r+1)`-Type families achieve strictly larger
central-ULA `generalUDOF` than MISC (and than SNA whenever `(N / 2) % 2 = 1`). -/
theorem generalUDOF_new4r_and_new4r1_vs_sna_misc {N : ℕ} (hN : 18 ≤ N) :
    ∀ D ∈ (new4rType1Spacings (modZeroR N) (modZeroK N) ::
        [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
          new4r1Type5Spacings].map (fun f ↦ f (modOneR N) (modOneK N))),
      generalUDOF (sensorFinset (miscSpacings N)) < generalUDOF (sensorFinset D) ∧
        ((N / 2) % 2 = 1 →
          generalUDOF (sensorFinset (snaSpacings N)) < generalUDOF (sensorFinset D)) := by
  have hmisc := (generalUDOF_misc (by omega : 12 ≤ N)).2
  intro D hD
  have ⟨hgD, hlt_m, hlt_s⟩ : generalUDOF (sensorFinset D) = uDOF (aperture D) ∧
      miscNominalUDOF N < (uDOF (aperture D) : ℚ) ∧
      snaNominalUDOF N < (uDOF (aperture D) : ℚ) := by
    rcases List.mem_cons.mp hD with rfl | hmem
    · obtain ⟨hm, hs⟩ := uDOF_sna_and_misc_lt_new4rType1 hN
      exact ⟨generalUDOF_new4rType1 (three_le_modZeroR (by omega)) (modZeroK_bounds N).1, hm, hs⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hm, hs, _, _⟩ := uDOF_and_weight_two_new4r1_vs_sna_misc hN f hf
      have hr : 3 ≤ modOneR N := by rw [modOneR_def]; omega
      exact ⟨generalUDOF_new4r1_eq_uDOF hr (modOneK_bounds N).2.1
        (by simpa using List.mem_map_of_mem (f := fun h ↦ h (modOneR N) (modOneK N)) hf), hm, hs⟩
  refine ⟨Int.cast_lt (R := ℚ).mp (by rwa [hmisc, hgD]), fun hodd ↦ ?_⟩
  exact Int.cast_lt (R := ℚ).mp (by rwa [(generalUDOF_sna hodd (by omega)).2, hgD])
/-- Along `{N : ℕ | (N / 2) % 2 = 1}`, the central-ULA `generalUDOF` ratio over
`max(generalUDOF_SNA, generalUDOF_MISC)` converges to `4 / 3` for `(4r)`-Type 1 and all five
`(4r+1)`-Type families as `N → ∞`. -/
theorem tendsto_generalUDOF_div_max_sna_misc :
    ∀ g ∈ ((fun N : ℕ ↦ new4rType1Spacings (modZeroR N) (modZeroK N)) ::
        [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
          new4r1Type5Spacings].map (fun f (N : ℕ) ↦ f (modOneR N) (modOneK N))),
      Filter.Tendsto (fun N : ℕ ↦
        (generalUDOF (sensorFinset (g N)) : ℝ) /
          max (generalUDOF (sensorFinset (snaSpacings N)) : ℝ)
            (generalUDOF (sensorFinset (miscSpacings N)) : ℝ))
        (Filter.atTop ⊓ Filter.principal {N : ℕ | (N / 2) % 2 = 1}) (nhds (4 / 3 : ℝ)) := by
  intro g hg
  have ⟨htend, heq⟩ : Filter.Tendsto (fun N : ℕ ↦ (uDOF (aperture (g N)) : ℝ) /
        max (snaNominalUDOF N : ℝ) (miscNominalUDOF N : ℝ)) Filter.atTop (nhds (4 / 3 : ℝ)) ∧
      ∀ N : ℕ, 18 ≤ N → generalUDOF (sensorFinset (g N)) = uDOF (aperture (g N)) := by
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact ⟨tendsto_uDOF_new4rType1_div_max_sna_misc, fun N hN ↦
        generalUDOF_new4rType1 (three_le_modZeroR (by omega)) (modZeroK_bounds N).1⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
      refine ⟨tendsto_uDOF_new4r1_div_max_sna_misc f hf, fun N hN ↦ ?_⟩
      have hr : 3 ≤ modOneR N := by rw [modOneR_def]; omega
      exact generalUDOF_new4r1_eq_uDOF hr (modOneK_bounds N).2.1
        (by simpa using List.mem_map_of_mem (f := fun h ↦ h (modOneR N) (modOneK N)) hf)
  refine (htend.mono_left inf_le_left).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.mpr ⟨18, fun N hN hodd ↦ ?_⟩
  have hsna : (generalUDOF (sensorFinset (snaSpacings N)) : ℝ) = (snaNominalUDOF N : ℝ) := by
    exact_mod_cast (generalUDOF_sna hodd (by omega)).2
  have hmisc : (generalUDOF (sensorFinset (miscSpacings N)) : ℝ) = (miscNominalUDOF N : ℝ) := by
    exact_mod_cast (generalUDOF_misc (by omega)).2
  rw [heq N hN, hsna, hmisc]

end Papers.arxiv_2208_05263

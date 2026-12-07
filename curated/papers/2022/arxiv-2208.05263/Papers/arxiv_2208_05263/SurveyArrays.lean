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

public import Papers.arxiv_2208_05263.ModThreeArrays
public import Papers.arxiv_2208_05263.ReferenceArrays

import Mathlib.Tactic

/-!
# Remaining Table I Survey Low-Redundancy Linear Arrays

Formalizes the remaining six prior-art low-redundancy linear array (LRA) families listed in Table I
(`\label{table:redundancy thickapprox2}`, lines 316–368) of Shidong Zhang, Zhengchun Zhou, Guolong
Cui, Xiaohu Tang, and Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of
Arrival Estimation" (`arXiv:2208.05263v1`), completing 100% coverage of all 14 rows of Table I:
Wichmann (1962), Bracewell (1966), Dong `(4r+3)`-Type-10 (2010), Nested Array (NA, 2010),
Improved Nested Array (INA, 2016), and Augmented Nested Array II (ANAI-2, 2017), together with the
`N = 9` weight boundary case of MISC (Table I, row 14).

## Main declarations

- `Papers.arxiv_2208_05263.wichmannSpacings`, `wichmannPattern`, `isHoleFree_wichmann`,
  `uDOF_wichmann`, `weight_wichmann`: Wichmann (1962) array (`linebarger4r3Spacings r 4`).
- `Papers.arxiv_2208_05263.bracewellSpacings`, `isHoleFree_bracewell`, `uDOF_bracewell`,
  `weight_bracewell`, `counterexample_bracewell_odd_uDOF_typo`: Bracewell (1966) array.
- `Papers.arxiv_2208_05263.dong4r3Spacings`, `dong4r3Pattern`, `isHoleFree_dong4r3`,
  `uDOF_dong4r3`, `weight_dong4r3`: Dong `(4r+3)`-Type-10 (2010) array.
- `Papers.arxiv_2208_05263.naSpacings`, `isHoleFree_na`, `uDOF_na`, `weight_na`,
  `counterexample_na_even_weights`: Pal–Vaidyanathan Nested Array (2010).
- `Papers.arxiv_2208_05263.inaSpacings`, `isHoleFree_ina`, `uDOF_ina`, `weight_ina`:
  Improved Nested Array (2016).
- `Papers.arxiv_2208_05263.anai2Spacings`, `isHoleFree_anai2`, `uDOF_anai2`, `weight_anai2`,
  `counterexample_anai2_mod4_two_three`: Augmented Nested Array II (2017).
- `Papers.arxiv_2208_05263.weight_misc_nine`, `counterexample_misc_weight3`,
  `counterexample_table1_small_r_weights`: MISC `N ∈ {8, 9, 10, 11}` boundary weights and
  small-`r` sharpness witnesses for Table I rows 1, 4, 5, 6, 8.

## Source correspondence

- Table I (`\label{table:redundancy thickapprox2}`, row 1, Wichmann, line 316):
  `wichmannSpacings`, `wichmannPattern`, `isHoleFree_wichmann`, `uDOF_wichmann`, `weight_wichmann`.
- Table I (`\label{table:redundancy thickapprox2}`, row 2, Bracewell, lines 317–325):
  `bracewellSpacings`, `isHoleFree_bracewell`, `uDOF_bracewell`, `weight_bracewell`.
- Table I (`\label{table:redundancy thickapprox2}`, row 6, `(4r+3)`-Type-10, line 329):
  `dong4r3Spacings`, `dong4r3Pattern`, `isHoleFree_dong4r3`, `uDOF_dong4r3`, `weight_dong4r3`.
- Table I (`\label{table:redundancy thickapprox2}`, row 10, NA, lines 333–341):
  `naSpacings`, `isHoleFree_na`, `uDOF_na`, `weight_na`.
- Table I (`\label{table:redundancy thickapprox2}`, row 11, INA, lines 342–350):
  `inaSpacings`, `isHoleFree_ina`, `uDOF_ina`, `weight_ina`.
- Table I (`\label{table:redundancy thickapprox2}`, row 13, ANAI-2, lines 357–368):
  `anai2Spacings`, `isHoleFree_anai2`, `uDOF_anai2`, `weight_anai2`.
- Table I (`\label{table:redundancy thickapprox2}`, row 14, MISC `N ∈ {8, 9, 10, 11}`, line 370):
  `weight_misc_nine`, `counterexample_misc_weight3`.

## Formalization Notes

- Table I row 2 (Bracewell, line 320): prints `N^2 / N + N + 3 / 2` for odd `N` instead of
  `N^2 / 2 + N + 3 / 2` (`counterexample_bracewell_odd_uDOF_typo`, `uDOF_bracewell`).
- Table I row 10 (NA, lines 338–341): prints `w(2) = \lfloor (N - 1) / 2 \rfloor - 1` and
  `w(3) = \lfloor (N - 1) / 2 \rfloor - 2`, which are `1` too small for even `N ≥ 6`
  (`counterexample_na_even_weights`, `weight_na`).
- Table I row 13 (ANAI-2, lines 360–362): for `N ≡ 2, 3 (mod 4)`, the printed spacing array with
  central step `m + 1` (`m = (N - 2) / 2` or `(N - 3) / 2`) has `uDOF` `N^2 / 2 + N - 3`
  (`N ≡ 2 mod 4`) and `N^2 / 2 + N - 9 / 2` (`N ≡ 3 mod 4`) rather than the printed
  `N^2 / 2 + 2N - 5` / `N^2 / 2 + 2N - 11 / 2` (`counterexample_anai2_mod4_two_three`,
  `uDOF_anai2`).
- Table I row 14 (MISC, line 370): prints `w(3) = 1` for all `N ≠ 9`, whereas `w(3) = 2` for all
  `N ∈ {8, 9, 10, 11}` (`counterexample_misc_weight3`, `weight_misc_nine`).
- Table I rows 1, 4, 5, 6, 8 (lines 316, 327–329, 331): small-`r` boundary deviations in `w(3)`
  at `r = 2` (rows 1, 5, 6) and `r = 3` (rows 4, 8) (`counterexample_table1_small_r_weights`).
-/

public section

namespace Papers.arxiv_2208_05263

/-! ### Private Helpers -/

private theorem mem_sub_co {S : Finset ℤ} {u v x : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : u - v = x) :
    x ∈ diffCoarray S := h ▸ sub_mem_diffCoarray hu hv

private theorem holeFree_of_pos {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x)
    (hcov : ∀ x : ℤ, 1 ≤ x → x ≤ aperture D → x ∈ diffCoarray (sensorFinset D)) :
    IsHoleFree (sensorFinset D) (aperture D) :=
  isHoleFree_of_pos_diffs (zero_mem_sensorFinset D)
    (fun _ hs ↦ aperture_def D ▸ bounds_of_mem_sensorFinset
      (fun y hy ↦ le_trans (by decide) (hpos y hy)) hs) hcov

private theorem countAdjPairs_ge4_prefix {a b : ℤ} (ha : a ≤ 3) {M R : List ℤ}
    (hM : ∀ x ∈ M, 4 ≤ x) : countAdjPairs a b (M ++ R) = countAdjPairs a b R := by
  induction M with
  | nil => rfl
  | cons m M' ih =>
    have := hM m List.mem_cons_self
    rw [List.cons_append, ← ih fun x hx ↦ hM x (List.mem_cons_of_mem m hx)]
    cases M' ++ R <;> simp only [countAdjPairs_singleton, countAdjPairs_nil,
      countAdjPairs_cons_cons]; split_ifs <;> omega

private theorem countAdjTriples_ge4_prefix {a b c : ℤ} (ha : a ≤ 3) {M R : List ℤ}
    (hM : ∀ x ∈ M, 4 ≤ x) : countAdjTriples a b c (M ++ R) = countAdjTriples a b c R := by
  induction M with
  | nil => rfl
  | cons m M' ih =>
    have := hM m List.mem_cons_self
    rw [List.cons_append, ← ih fun x hx ↦ hM x (List.mem_cons_of_mem m hx)]
    rcases M' ++ R with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [countAdjTriples_singleton,
      countAdjTriples_nil, countAdjTriples_pair, countAdjTriples_cons_cons_cons]
    split_ifs <;> omega

private theorem countAdj_mid_ge4_survey {M : List ℤ} (hM_ne : M ≠ []) (hM : ∀ x ∈ M, 4 ≤ x)
    {a b c : ℤ} (L R : List ℤ) (ha : a ≤ 3 := by omega) (hb : b ≤ 3 := by omega)
    (hc : c ≤ 3 := by omega) :
    countAdjPairs a b (L ++ M ++ R) = countAdjPairs a b L + countAdjPairs a b R ∧
      countAdjTriples a b c (L ++ M ++ R) = countAdjTriples a b c L + countAdjTriples a b c R := by
  rcases M with _ | ⟨m, M'⟩
  · contradiction
  · have hm := hM m List.mem_cons_self
    have hpR : countAdjPairs a b (m :: (M' ++ R)) = countAdjPairs a b R :=
      countAdjPairs_ge4_prefix ha hM
    have htR : countAdjTriples a b c (m :: (M' ++ R)) = countAdjTriples a b c R :=
      countAdjTriples_ge4_prefix ha hM
    rw [List.append_assoc, List.cons_append]; constructor
    · induction L with
      | nil => simpa using hpR
      | cons x L' ih =>
        rcases L' with _ | ⟨y, L''⟩
        · simp only [List.singleton_append, countAdjPairs_cons_cons, countAdjPairs_singleton,
            zero_add, hpR]; split_ifs <;> omega
        · simp only [List.cons_append, countAdjPairs_cons_cons] at ih ⊢; omega
    · induction L with
      | nil => simpa using htR
      | cons x L' ih =>
        rcases L' with _ | ⟨y, _ | ⟨z, L''⟩⟩
        · rcases hU : M' ++ R with _ | ⟨u, U⟩
          · rw [hU] at htR; simpa using htR
          · rw [hU] at htR
            simp only [List.singleton_append, countAdjTriples_cons_cons_cons,
              countAdjTriples_singleton, zero_add, htR]; split_ifs <;> omega
        · simp only [List.cons_append, List.nil_append, countAdjTriples_cons_cons_cons,
            countAdjTriples_pair, countAdjTriples_singleton, zero_add] at ih ⊢
          rw [ih]; split_ifs <;> omega
        · simp only [List.cons_append, countAdjTriples_cons_cons_cons] at ih ⊢; omega

private theorem weights_split_mid_survey (D : List ℤ) {L M R : List ℤ} (hD : D = L ++ M ++ R)
    (hpos : ∀ x ∈ D, 1 ≤ x) (hM_ne : M ≠ []) (hM_ge : ∀ x ∈ M, 4 ≤ x) :
    weight (sensorFinset D) 1 = L.count 1 + R.count 1 ∧
      weight (sensorFinset D) 2 =
        L.count 2 + R.count 2 + countAdjPairs 1 1 L + countAdjPairs 1 1 R ∧
      weight (sensorFinset D) 3 = L.count 3 + R.count 3 + countAdjPairs 1 2 L +
        countAdjPairs 1 2 R + countAdjPairs 2 1 L + countAdjPairs 2 1 R +
        countAdjTriples 1 1 1 L + countAdjTriples 1 1 1 R := by
  rw [hD] at hpos ⊢
  have hcnt : ∀ {d : ℤ}, d ≤ 3 → M.count d = 0 := fun hd ↦
    List.count_eq_zero.mpr fun hmem ↦ by have := hM_ge _ hmem; omega
  obtain ⟨hp11, ht111⟩ := countAdj_mid_ge4_survey hM_ne hM_ge (a := 1) (b := 1) (c := 1) L R
  have hp12 := (countAdj_mid_ge4_survey hM_ne hM_ge (a := 1) (b := 2) (c := 1) L R).1
  have hp21 := (countAdj_mid_ge4_survey hM_ne hM_ge (a := 2) (b := 1) (c := 1) L R).1
  refine ⟨?_, ?_, ?_⟩
  · rw [weight_sensorFinset_one hpos, List.count_append, List.count_append, hcnt (by omega)]; omega
  · rw [weight_sensorFinset_two hpos, List.count_append, List.count_append, hcnt (by omega), hp11]
    omega
  · rw [weight_sensorFinset_three hpos, List.count_append, List.count_append, hcnt (by omega),
      hp12, hp21, ht111]; omega

private theorem weights_one_block_ge4 {D M : List ℤ} {t : ℕ}
    (hD : D = List.replicate t 1 ++ M) (hpos : ∀ x ∈ D, 1 ≤ x)
    (hM_ne : M ≠ []) (hM_ge : ∀ x ∈ M, 4 ≤ x) :
    weight (sensorFinset D) 1 = t ∧ weight (sensorFinset D) 2 = t - 1 ∧
      weight (sensorFinset D) 3 = t - 2 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey D (L := List.replicate t 1) (M := M) (R := [])
    (by simpa using hD) hpos hM_ne hM_ge
  rw [w1, w2, w3]; simp [List.count_replicate]

private theorem mem_block_scanl (P : List ℤ) (m : ℕ) (step : ℤ) (Q : List ℤ) (j : ℤ)
    (hj0 : 0 ≤ j) (hj1 : j ≤ (m : ℤ)) :
    P.sum + step * j ∈ sensorFinset (P ++ List.replicate m step ++ Q) := by
  rw [sensorFinset_def, positionsOfSpacings_def, scanl_add_append_toFinset,
    scanl_add_append_toFinset, zero_add, scanl_add_replicate_toFinset]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_arithProg_int_iff.mpr
    ⟨j, hj0, hj1, rfl⟩))

private theorem mem_block_eq {D : List ℤ} (P : List ℤ) (m : ℕ) (step : ℤ) (Q : List ℤ)
    (hD : D = P ++ List.replicate m step ++ Q) (j x : ℤ) (hj0 : 0 ≤ j) (hj1 : j ≤ (m : ℤ))
    (hx : x = P.sum + step * j) : x ∈ sensorFinset D := by
  rw [hD, hx]; exact mem_block_scanl P m step Q j hj0 hj1

private theorem uDOF_even_odd_of_isHoleFree {N : ℕ} {D : List ℤ} (fE fO : ℤ → ℤ) {qE qO : ℚ}
    (hHF : IsHoleFree (sensorFinset D) (aperture D))
    (hap : aperture D = if N % 2 = 0 then fE ((N / 2 : ℕ) : ℤ) else fO ((N / 2 : ℕ) : ℤ))
    (hL : 0 ≤ aperture D)
    (hE : ∀ m : ℕ, (N : ℚ) = 2 * (m : ℚ) → 2 * (fE m : ℚ) + 1 = qE)
    (hO : ∀ m : ℕ, (N : ℚ) = 2 * (m : ℚ) + 1 → 2 * (fO m : ℚ) + 1 = qO) :
    (uDOF (aperture D) : ℚ) = (if N % 2 = 0 then qE else qO) ∧
      generalUDOF (sensorFinset D) = uDOF (aperture D) := by
  refine ⟨?_, generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩ hHF hL⟩
  have hdiv : 2 * (N / 2) + N % 2 = N := Nat.div_add_mod N 2
  rw [uDOF_def, hap]; generalize N / 2 = m at hdiv ⊢
  by_cases he : N % 2 = 0
  · simp only [he, ↓reduceIte]; push_cast
    exact hE m (by exact_mod_cast (show (N : ℤ) = 2 * (m : ℤ) by omega))
  · simp only [he, ↓reduceIte]; push_cast
    exact hO m (by exact_mod_cast (show (N : ℤ) = 2 * (m : ℤ) + 1 by omega))

/-! ### 1. Wichmann (1962) Array (Table I, Row 1, Line 316) -/

/-- Wichmann (1962) spacing array `\{1^r, (2r+2)^{r+1}, (4r+3)^{2r+1}, (2r+1)^r, r+1, 1^r\}`
(`N = 6r + 4, r ≥ 1`), coinciding with `linebarger4r3Spacings r 4`. -/
def wichmannSpacings (r : ℕ) : List ℤ := linebarger4r3Spacings r 4

theorem wichmannSpacings_def (r : ℕ) : wichmannSpacings r = linebarger4r3Spacings r 4 := by rfl

/-- Structured `SpacingPattern` of `wichmannSpacings r` with base `4r + 3`. -/
def wichmannPattern (r : ℕ) : SpacingPattern := linebarger4r3Pattern r 4

theorem wichmannPattern_def (r : ℕ) : wichmannPattern r = linebarger4r3Pattern r 4 := by rfl

@[simp, grind =] theorem toSpacings_wichmannPattern (r : ℕ) :
    (wichmannPattern r).toSpacings = wichmannSpacings r := toSpacings_linebarger4r3Pattern r 4

/-- `wichmannPattern r` satisfies `s_1 + s_2 = (4r + 3) - 1`. -/
theorem isIshiguroDongPattern_wichmann (r : ℕ) : (wichmannPattern r).IsIshiguroDongPattern :=
  isIshiguroDongPattern_linebarger4r3 r 4

/-- `wichmannSpacings r` has `6r + 4` distinct sensor positions when `1 ≤ r`. -/
theorem card_sensorFinset_wichmann {r : ℕ} (hr : 1 ≤ r) :
    ((sensorFinset (wichmannSpacings r)).card : ℤ) = 6 * (r : ℤ) + 4 :=
  card_sensorFinset_linebarger4r3 hr (by decide)

/-- The aperture of `wichmannSpacings r` is `12r^2 + 18r + 6` when `1 ≤ r`. -/
theorem aperture_wichmann {r : ℕ} (hr : 1 ≤ r) :
    aperture (wichmannSpacings r) = 12 * (r : ℤ) ^ 2 + 18 * (r : ℤ) + 6 := by
  rw [wichmannSpacings_def, aperture_linebarger4r3 hr (by decide)]; ring

/-- For `1 ≤ r`, `wichmannSpacings r` is hole-free over its aperture. -/
theorem isHoleFree_wichmann {r : ℕ} (hr : 1 ≤ r) :
    IsHoleFree (sensorFinset (wichmannSpacings r)) (aperture (wichmannSpacings r)) :=
  isHoleFree_linebarger4r3 hr (by decide)

/-- Restricted and general uDOF `(2N^2 + 2N - 1) / 3` of `wichmannSpacings r` (`1 ≤ r`,
`N = 6r + 4`). -/
theorem uDOF_wichmann {r N : ℕ} (hr : 1 ≤ r) (hN : (N : ℤ) = 6 * (r : ℤ) + 4) :
    (uDOF (aperture (wichmannSpacings r)) : ℚ) = (2 * (N : ℚ) ^ 2 + 2 * (N : ℚ) - 1) / 3 ∧
      generalUDOF (sensorFinset (wichmannSpacings r)) = uDOF (aperture (wichmannSpacings r)) := by
  obtain ⟨hu, hg⟩ := uDOF_linebarger4r3 hr (by decide) hN
  exact ⟨by rw [wichmannSpacings_def, hu]; ring, hg⟩

/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `wichmannSpacings r` (`3 ≤ r`). -/
theorem weight_wichmann {r : ℕ} (hr : 3 ≤ r) :
    weight (sensorFinset (wichmannSpacings r)) 1 = 2 * r ∧
      weight (sensorFinset (wichmannSpacings r)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (wichmannSpacings r)) 3 = 2 * r - 4 :=
  weight_linebarger4r3 hr 4

/-! ### 2. Bracewell (1966) Array (Table I, Row 2, Lines 317–325) -/

/-- Bracewell (1966) spacing array with half-parameter `m = N / 2`:
`\{1^{m-1}, m+1, m^{m-1}\}` for even `N`, and `\{1^m, m+2, (m+1)^{m-1}\}` for odd `N`. -/
def bracewellSpacings (N : ℕ) : List ℤ :=
  let m := N / 2
  if N % 2 = 0 then List.replicate (m - 1) 1 ++ [(m : ℤ) + 1] ++ List.replicate (m - 1) (m : ℤ)
  else List.replicate m 1 ++ [(m : ℤ) + 2] ++ List.replicate (m - 1) ((m : ℤ) + 1)

theorem bracewellSpacings_def (N : ℕ) : bracewellSpacings N =
    if N % 2 = 0 then
      List.replicate (N / 2 - 1) 1 ++ [((N / 2 : ℕ) : ℤ) + 1] ++
        List.replicate (N / 2 - 1) ((N / 2 : ℕ) : ℤ)
    else
      List.replicate (N / 2) 1 ++ [((N / 2 : ℕ) : ℤ) + 2] ++
        List.replicate (N / 2 - 1) (((N / 2 : ℕ) : ℤ) + 1) := by rfl

/-- Every spacing in `bracewellSpacings N` is at least `1` when `2 ≤ N`. -/
theorem one_le_of_mem_bracewellSpacings {N : ℕ} (hN : 2 ≤ N) {x : ℤ}
    (hx : x ∈ bracewellSpacings N) : 1 ≤ x := by
  rw [bracewellSpacings_def] at hx; split_ifs at hx <;> (simp at hx; omega)

/-- `bracewellSpacings N` has `N` distinct sensor positions when `2 ≤ N`. -/
theorem card_sensorFinset_bracewell {N : ℕ} (hN : 2 ≤ N) :
    (sensorFinset (bracewellSpacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_bracewellSpacings hN),
    bracewellSpacings_def]
  split_ifs <;> simp <;> omega

/-- Closed-form aperture of `bracewellSpacings N` when `2 ≤ N`. -/
theorem aperture_bracewell {N : ℕ} (hN : 2 ≤ N) :
    aperture (bracewellSpacings N) =
      if N % 2 = 0 then ((N / 2 : ℕ) : ℤ) ^ 2 + ((N / 2 : ℕ) : ℤ)
      else ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * ((N / 2 : ℕ) : ℤ) + 1 := by
  rw [bracewellSpacings_def]
  split_ifs <;> simp only [aperture_append, aperture_replicate, aperture_cons, aperture_nil,
    show ((N / 2 - 1 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 1 by omega] <;> ring

/-- For `4 ≤ N`, `bracewellSpacings N` is hole-free over its aperture. -/
theorem isHoleFree_bracewell {N : ℕ} (hN : 4 ≤ N) :
    IsHoleFree (sensorFinset (bracewellSpacings N)) (aperture (bracewellSpacings N)) := by
  refine holeFree_of_pos (fun _ ↦ one_le_of_mem_bracewellSpacings (by omega)) fun x hx1 hx2 ↦ ?_
  rw [aperture_bracewell (by omega)] at hx2; rw [bracewellSpacings_def]
  set m : ℕ := N / 2; have hm : 2 ≤ m := by omega
  by_cases he : N % 2 = 0
  · simp only [he, ↓reduceIte] at hx2 ⊢
    set D := List.replicate (m - 1) (1 : ℤ) ++ [(m : ℤ) + 1] ++ List.replicate (m - 1) (m : ℤ)
    set S := sensorFinset D
    have hA : ∀ a : ℤ, 0 ≤ a → a ≤ (m : ℤ) - 1 → a ∈ S := fun a ha0 ha1 ↦
      mem_block_eq [] (m - 1) 1 ([(m : ℤ) + 1] ++ List.replicate (m - 1) (m : ℤ))
        (by simp [D, List.append_assoc]) a a ha0 (by omega) (by simp)
    have hB : ∀ b : ℤ, 0 ≤ b → b ≤ (m : ℤ) - 1 → 2 * (m : ℤ) + (m : ℤ) * b ∈ S := fun b hb0 hb1 ↦
      mem_block_eq (List.replicate (m - 1) 1 ++ [(m : ℤ) + 1]) (m - 1) (m : ℤ) []
        (by simp [D]) b _ hb0 (by omega)
        (by simp only [List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul,
          show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]; ring)
    by_cases hx_lt : x ≤ (m : ℤ) - 1
    · exact mem_sub_co (hA x (by omega) hx_lt) (hA 0 le_rfl (by omega)) (by ring)
    · by_cases hx_eq : x = (m : ℤ)
      · exact mem_sub_co (hB 1 (by omega) (by omega)) (hB 0 le_rfl (by omega)) (by omega)
      · set q := (x - 1 - (m : ℤ)) / (m : ℤ); set r := (x - 1 - (m : ℤ)) % (m : ℤ)
        have hdiv := Int.mul_ediv_add_emod (x - 1 - (m : ℤ)) (m : ℤ)
        have hr0 := Int.emod_nonneg (x - 1 - (m : ℤ)) (by omega : (m : ℤ) ≠ 0)
        have hrm := Int.emod_lt_of_pos (x - 1 - (m : ℤ)) (by omega : 0 < (m : ℤ))
        have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
        have hqm : q ≤ (m : ℤ) - 1 := by nlinarith
        exact mem_sub_co (hB q hq0 hqm) (hA ((m : ℤ) - 1 - r) (by omega) (by omega)) (by linarith)
  · simp only [he, ↓reduceIte] at hx2 ⊢
    set D := List.replicate m (1 : ℤ) ++ [(m : ℤ) + 2] ++ List.replicate (m - 1) ((m : ℤ) + 1)
    set S := sensorFinset D
    have hA : ∀ a : ℤ, 0 ≤ a → a ≤ (m : ℤ) → a ∈ S := fun a ha0 ha1 ↦
      mem_block_eq [] m 1 ([(m : ℤ) + 2] ++ List.replicate (m - 1) ((m : ℤ) + 1))
        (by simp [D, List.append_assoc]) a a ha0 ha1 (by simp)
    have hB : ∀ b : ℤ, 0 ≤ b → b ≤ (m : ℤ) - 1 → 2 * ((m : ℤ) + 1) + ((m : ℤ) + 1) * b ∈ S :=
      fun b hb0 hb1 ↦ mem_block_eq (List.replicate m 1 ++ [(m : ℤ) + 2]) (m - 1) ((m : ℤ) + 1) []
        (by simp [D]) b _ hb0 (by omega)
        (by simp only [List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul]; ring)
    by_cases hx_lt : x ≤ (m : ℤ)
    · exact mem_sub_co (hA x (by omega) hx_lt) (hA 0 le_rfl (by omega)) (by ring)
    · by_cases hx_eq : x = (m : ℤ) + 1
      · exact mem_sub_co (hB 1 (by omega) (by omega)) (hB 0 le_rfl (by omega)) (by omega)
      · set M : ℤ := (m : ℤ) + 1
        set q := (x - 1 - M) / M; set r := (x - 1 - M) % M
        have hdiv := Int.mul_ediv_add_emod (x - 1 - M) M
        have hr0 := Int.emod_nonneg (x - 1 - M) (by omega : M ≠ 0)
        have hrm := Int.emod_lt_of_pos (x - 1 - M) (by omega : 0 < M)
        have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
        have hqm : q ≤ (m : ℤ) - 1 := by nlinarith
        exact mem_sub_co (hB q hq0 hqm) (hA (M - 1 - r) (by omega) (by omega)) (by linarith)

/-- Repaired restricted and general uDOF of `bracewellSpacings N` (`4 ≤ N`):
`N^2 / 2 + N + 1` (even `N`) and `N^2 / 2 + N + 3 / 2` (odd `N`). -/
theorem uDOF_bracewell {N : ℕ} (hN : 4 ≤ N) :
    (uDOF (aperture (bracewellSpacings N)) : ℚ) =
        (if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + (N : ℚ) + 1
        else (N : ℚ) ^ 2 / 2 + (N : ℚ) + 3 / 2) ∧
      generalUDOF (sensorFinset (bracewellSpacings N)) = uDOF (aperture (bracewellSpacings N)) := by
  have hap := aperture_bracewell (by omega : 2 ≤ N)
  exact uDOF_even_odd_of_isHoleFree (fun m ↦ m ^ 2 + m) (fun m ↦ m ^ 2 + 2 * m + 1)
    (isHoleFree_bracewell hN) hap (by rw [hap]; split_ifs <;> positivity)
    (fun _ hNq ↦ by push_cast; rw [hNq]; ring) (fun _ hNq ↦ by push_cast; rw [hNq]; ring)

/-- Counterexample to the clerical Table I row 2 (line 320) odd-`N` uDOF print
`N^2 / N + N + 3 / 2`: at `N = 5`, `generalUDOF = 19 ≠ 5^2 / 5 + 5 + 3 / 2`. -/
theorem counterexample_bracewell_odd_uDOF_typo :
    (generalUDOF (sensorFinset (bracewellSpacings 5)) : ℚ) = 19 ∧
      (generalUDOF (sensorFinset (bracewellSpacings 5)) : ℚ) ≠
        (5 : ℚ) ^ 2 / 5 + 5 + 3 / 2 := by
  obtain ⟨hu, hg⟩ := uDOF_bracewell (N := 5) (by decide)
  rw [hg]; norm_num at hu; rw [hu]; norm_num

/-- Exact co-array weights `((N - 1) / 2, (N - 1) / 2 - 1, (N - 1) / 2 - 2)` of
`bracewellSpacings N` for `8 ≤ N`. -/
theorem weight_bracewell {N : ℕ} (hN : 8 ≤ N) :
    weight (sensorFinset (bracewellSpacings N)) 1 = (N - 1) / 2 ∧
      weight (sensorFinset (bracewellSpacings N)) 2 = (N - 1) / 2 - 1 ∧
      weight (sensorFinset (bracewellSpacings N)) 3 = (N - 1) / 2 - 2 := by
  have hpos : ∀ x ∈ bracewellSpacings N, 1 ≤ x :=
    fun _ hx ↦ one_le_of_mem_bracewellSpacings (by omega) hx
  by_cases he : N % 2 = 0
  · obtain ⟨w1, w2, w3⟩ := weights_one_block_ge4 (t := N / 2 - 1)
      (M := [((N / 2 : ℕ) : ℤ) + 1] ++ List.replicate (N / 2 - 1) ((N / 2 : ℕ) : ℤ))
      (by simp [bracewellSpacings, he, List.append_assoc]) hpos (by simp)
      (fun x hx ↦ by simp at hx; omega)
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨w1, w2, w3⟩ := weights_one_block_ge4 (t := N / 2)
      (M := [((N / 2 : ℕ) : ℤ) + 2] ++ List.replicate (N / 2 - 1) (((N / 2 : ℕ) : ℤ) + 1))
      (by simp [bracewellSpacings, he, List.append_assoc]) hpos (by simp)
      (fun x hx ↦ by simp at hx; omega)
    exact ⟨by omega, by omega, by omega⟩

/-! ### 3. Dong `(4r+3)`-Type-10 Array (Table I, Row 6, Line 329) -/

/-- Dong (2010) `(4r+3)`-Type-10 spacing list
`\{1^r, (2r+2)^r, (4r+3)^{\max(2r+k-3, 0)}, (2r+1)^{r+1}, r+1, 1^r\}`. -/
def dong4r3Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 2) ++
    List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
    List.replicate (r + 1) (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1

theorem dong4r3Spacings_def (r : ℕ) (k : ℤ) :
    dong4r3Spacings r k = List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 2) ++
      List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
      List.replicate (r + 1) (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 := by rfl

/-- Structured `SpacingPattern` of `dong4r3Spacings r k` with base `4r + 3`. -/
def dong4r3Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 2), 4 * (r : ℤ) + 3,
    (2 * (r : ℤ) + k - 3).toNat,
    List.replicate (r + 1) (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩

theorem dong4r3Pattern_def (r : ℕ) (k : ℤ) :
    dong4r3Pattern r k = ⟨List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 2),
      4 * (r : ℤ) + 3, (2 * (r : ℤ) + k - 3).toNat,
      List.replicate (r + 1) (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩ := by rfl

@[simp, grind =] theorem toSpacings_dong4r3Pattern (r : ℕ) (k : ℤ) :
    (dong4r3Pattern r k).toSpacings = dong4r3Spacings r k := by
  simp [SpacingPattern.toSpacings_def, dong4r3Pattern, dong4r3Spacings, List.append_assoc]

/-- `dong4r3Pattern r k` satisfies the Ishiguro–Dong side-count identity `s_1 + s_2 = 4r + 2`. -/
theorem isIshiguroDongPattern_dong4r3 (r : ℕ) (k : ℤ) :
    (dong4r3Pattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [dong4r3Pattern]; omega

/-- Every spacing in `dong4r3Spacings r k` is at least `1`. -/
theorem one_le_of_mem_dong4r3Spacings {r : ℕ} {k x : ℤ} (hx : x ∈ dong4r3Spacings r k) : 1 ≤ x := by
  simp [dong4r3Spacings] at hx; omega

/-- `dong4r3Spacings r k` has `6r + k` distinct sensors when `1 ≤ r` and `1 ≤ k`. -/
theorem card_sensorFinset_dong4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ((sensorFinset (dong4r3Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_dong4r3Spacings)]
  simp [dong4r3Spacings]; omega

/-- Aperture `12r^2 + 4rk + 2r + 3k - 7` of `dong4r3Spacings r k` (`1 ≤ r, 1 ≤ k`). -/
theorem aperture_dong4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    aperture (dong4r3Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * r * k + 2 * r + 3 * k - 7 := by
  have hm : ((2 * (r : ℤ) + k - 3).toNat : ℤ) = 2 * r + k - 3 := by omega
  rw [aperture_def]; simp [dong4r3Spacings, hm]; ring

private def apDong4r3 (r : ℕ) (k : ℤ) : ℤ := 12 * (r : ℤ) ^ 2 + 4 * r * k + 2 * r + 3 * k - 7

private theorem dong4r3_mem_blocks {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    let R : ℤ := (r : ℤ); let S := sensorFinset (dong4r3Spacings r k)
    (∀ a : ℤ, 0 ≤ a ∧ a ≤ R → a ∈ S) ∧
    (∀ b : ℤ, 0 ≤ b ∧ b ≤ R → R + (2 * R + 2) * b ∈ S) ∧
    (∀ q : ℤ, 0 ≤ q ∧ q ≤ 2 * R + k - 3 → 2 * R ^ 2 + 3 * R + (4 * R + 3) * q ∈ S) ∧
    (∀ d : ℤ, 0 ≤ d ∧ d ≤ R + 2 → apDong4r3 r k - (2 * R + 1) * d ∈ S) ∧
    (∀ f : ℤ, 0 ≤ f ∧ f ≤ R → apDong4r3 r k - f ∈ S) := by
  intro R S; have hm : ((2 * R + k - 3).toNat : ℤ) = 2 * R + k - 3 := by omega
  let A := List.replicate r (1 : ℤ); let B := List.replicate r (2 * R + 2)
  let C := List.replicate (2 * R + k - 3).toNat (4 * R + 3)
  let D := List.replicate (r + 1) (2 * R + 1)
  have hF : ∀ f : ℤ, 0 ≤ f ∧ f ≤ R → apDong4r3 r k - f ∈ S := fun f hf ↦
    mem_block_eq (A ++ B ++ C ++ D ++ [R + 1]) r 1 []
      (by simp [dong4r3Spacings, A, B, C, D, R, List.append_assoc]) (R - f) _ (by omega)
      (by omega) (by simp only [A, B, C, D, List.sum_append, List.sum_replicate, List.sum_singleton,
        nsmul_eq_mul, hm, apDong4r3, R]; push_cast; ring)
  refine ⟨fun a ha ↦ mem_block_eq [] r 1 (B ++ C ++ D ++ [R + 1] ++ A)
      (by simp [dong4r3Spacings, A, B, C, D, R, List.append_assoc]) a a ha.1 ha.2 (by simp),
    fun b hb ↦ mem_block_eq A r (2 * R + 2) (C ++ D ++ [R + 1] ++ A)
      (by simp [dong4r3Spacings, A, C, D, R, List.append_assoc]) b _ hb.1 hb.2 (by simp [A, R]),
    fun q hq ↦ mem_block_eq (A ++ B) (2 * R + k - 3).toNat (4 * R + 3) (D ++ [R + 1] ++ A)
      (by simp [dong4r3Spacings, A, B, D, R, List.append_assoc]) q _ hq.1 (by omega)
      (by simp only [A, B, List.sum_append, List.sum_replicate, nsmul_eq_mul, R]; ring),
    fun d hd ↦ ?_, hF⟩
  rcases eq_or_lt_of_le hd.1 with rfl | _
  · simpa using hF 0 ⟨le_rfl, by omega⟩
  · exact mem_block_eq (A ++ B ++ C) (r + 1) (2 * R + 1) ([R + 1] ++ A)
      (by simp [dong4r3Spacings, A, B, C, R, List.append_assoc]) (R + 2 - d) _ (by omega)
      (by push_cast; omega) (by simp only [A, B, C, List.sum_append, List.sum_replicate,
        nsmul_eq_mul, hm, apDong4r3, R]; ring)

private theorem ext_dong4r3_CB {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) (b0 q : ℤ)
    (hbq : 0 ≤ b0 ∧ b0 ≤ r ∧ 0 ≤ q ∧ q ≤ 3 * r + k - 2 - b0)
    (hx : (4 * (r : ℤ) + 3) * q + (2 * r + 2) * b0 = x) :
    x ∈ diffCoarray (sensorFinset (dong4r3Spacings r k)) := by
  obtain ⟨hA, hB, hC, hD, _⟩ := dong4r3_mem_blocks hr hk
  by_cases hqM : q ≤ 2 * r + k - 3
  · exact mem_sub_co (hC q ⟨hbq.2.2.1, hqM⟩) (hB (r - b0) (by omega)) (by rw [← hx]; ring)
  · by_cases htop : q = 3 * r + k - 2 - b0
    · exact mem_sub_co (hD b0 (by omega)) (hA (r - 1) (by omega))
        (by simp [apDong4r3, ← hx, htop]; ring)
    · exact mem_sub_co (hD (3 * r + k - 1 - q) (by omega))
        (hB (3 * r + k - 3 - q - b0) (by omega)) (by simp [apDong4r3, ← hx]; ring)

private theorem ext_dong4r3_DC {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) (d0 q : ℤ)
    (hdq : 0 ≤ d0 ∧ d0 ≤ r + 2 ∧ 0 ≤ q ∧ q ≤ 3 * r + k - 1 - d0)
    (hxb : q ≤ 3 * r + k - 3 ∨ (q = 3 * r + k - 2 ∧ d0 = 0))
    (hx : (4 * (r : ℤ) + 3) * q + (2 * r + 1) * d0 = x) :
    x ∈ diffCoarray (sensorFinset (dong4r3Spacings r k)) := by
  obtain ⟨hA, hB, hC, hD, hF⟩ := dong4r3_mem_blocks hr hk
  by_cases hqM : q ≤ 2 * r + k - 3
  · exact mem_sub_co (hD (r + 2 - d0) (by omega)) (hC (2 * r + k - 3 - q) (by omega))
      (by simp [apDong4r3, ← hx]; ring)
  · rcases hxb with hq3 | ⟨hq2, hd0⟩
    · exact mem_sub_co (hD (3 * r + k - 1 - q - d0) (by omega))
        (hB (3 * r + k - 3 - q) (by omega)) (by simp [apDong4r3, ← hx]; ring)
    · exact mem_sub_co (hF 0 (by omega)) (hA (r - 1) (by omega))
        (by simp [apDong4r3, ← hx, hq2, hd0]; ring)

private theorem cov_small_dong4r3 {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * (r : ℤ) ^ 2 + 3 * r + 1) :
    x ∈ diffCoarray (sensorFinset (dong4r3Spacings r k)) := by
  obtain ⟨hA, hB, _, hD, hF⟩ := dong4r3_mem_blocks hr hk
  set R : ℤ := (r : ℤ); have hR : 1 ≤ R := by omega
  set t := x / (2 * R + 1); set s := x % (2 * R + 1)
  have hdiv := Int.mul_ediv_add_emod x (2 * R + 1)
  have hs : 0 ≤ s ∧ s < 2 * R + 1 ∧ 0 ≤ t :=
    ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega),
      Int.ediv_nonneg (by omega) (by omega)⟩
  by_cases hs0 : s = 0
  · exact ext_dong4r3_DC hr hk t 0 ⟨hs.2.2, by nlinarith, le_rfl, by nlinarith⟩
      (Or.inl (by omega)) (by nlinarith)
  · have hs1 : 1 ≤ s := by omega
    have htR : t ≤ R := by nlinarith
    by_cases hs_hi : R + 1 ≤ s
    · exact mem_sub_co (hF (2 * R + 1 - s) (by omega)) (hD (t + 1) (by omega)) (by nlinarith)
    · by_cases hts : t ≤ s
      · exact mem_sub_co (hB t (by omega)) (hA (R + t - s) (by omega)) (by nlinarith)
      · by_cases h2s : t ≤ 2 * s
        · exact ext_dong4r3_CB hr hk (2 * s - t) (t - s) (by omega) (by nlinarith)
        · exact ext_dong4r3_DC hr hk (t - 2 * s) s (by omega) (Or.inl (by omega)) (by nlinarith)

private theorem cov_large_dong4r3 {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hx1 : apDong4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 2) ≤ x) (hx2 : x ≤ apDong4r3 r k) :
    x ∈ diffCoarray (sensorFinset (dong4r3Spacings r k)) := by
  obtain ⟨hA, hB, _, hD, hF⟩ := dong4r3_mem_blocks hr hk
  set R : ℤ := (r : ℤ); have hR : 1 ≤ R := by omega
  set y := apDong4r3 r k - x
  set t := y / (2 * R + 1); set s := y % (2 * R + 1)
  have hdiv := Int.mul_ediv_add_emod y (2 * R + 1)
  have hs : 0 ≤ s ∧ s < 2 * R + 1 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
  have ht : 0 ≤ t ∧ t ≤ R + 2 := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  by_cases ht0 : t = 0
  · by_cases hsR : s ≤ R
    · exact mem_sub_co (hF 0 (by omega)) (hA s (by omega)) (by nlinarith)
    · exact mem_sub_co (hF (s - R) (by omega)) (hA R (by omega)) (by nlinarith)
  · by_cases hsR : s ≤ R
    · exact mem_sub_co (hD t ht) (hA s (by omega)) (by nlinarith)
    · by_cases hwt : s - R ≤ t
      · exact mem_sub_co (hD (t - (s - R)) (by omega)) (hB (s - R) (by omega)) (by nlinarith)
      · exact mem_sub_co (hF (s - R - t) (by omega)) (hB t (by omega)) (by nlinarith)

private theorem cov_mid_dong4r3 {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hx1 : 2 * (r : ℤ) ^ 2 + 3 * r + 2 ≤ x)
    (hx2 : x ≤ apDong4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 3)) :
    x ∈ diffCoarray (sensorFinset (dong4r3Spacings r k)) := by
  obtain ⟨hA, _, hC, _, hF⟩ := dong4r3_mem_blocks hr hk
  set R : ℤ := (r : ℤ); set c : ℤ := 4 * R + 3; set Q := x / c; set rem := x % c
  have hdiv : c * Q + rem = x := Int.mul_ediv_add_emod x c
  have hrem : 0 ≤ rem ∧ rem < c := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hL : apDong4r3 r k = c * (3 * R + k - 2) + R - 1 := by simp [apDong4r3, c, R]; ring
  set h : ℤ := ((r / 2 : ℕ) : ℤ)
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hR : R = 2 * h := by omega
    have hh : 1 ≤ h := by omega
    have hc : c = 8 * h + 3 := by omega
    have hlo : c * h + 3 * h + 2 ≤ c * Q + rem := by nlinarith
    have hhi : c * Q + rem ≤ c * (5 * h + k - 3) + 3 * h - 1 := by nlinarith
    have hQlo : h ≤ Q := by nlinarith
    have hQlo' : rem ≤ 3 * h + 1 → h + 1 ≤ Q := fun h' ↦ by nlinarith
    have hQhi : Q ≤ 5 * h + k - 3 := by nlinarith
    have hQhi' : 3 * h ≤ rem → Q ≤ 5 * h + k - 4 := fun h' ↦ by nlinarith
    by_cases h1 : rem ≤ h
    · have := hQlo' (by omega)
      exact ext_dong4r3_CB hr hk (2 * rem) (Q - rem) (by omega)
        (by rw [← hdiv]; dsimp only [c, R]; ring)
    · by_cases h2 : rem ≤ 3 * h
      · exact mem_sub_co (hC (Q - h) (by omega)) (hA (3 * h - rem) (by omega))
          (by rw [← hdiv]; dsimp only [c]; rw [hR]; ring)
      · by_cases h3 : rem ≤ 4 * h + 1
        · have := hQhi' (by omega)
          have hQv : 0 ≤ Q - (4 * h + 1 - rem) := by
            by_cases h31 : rem = 3 * h + 1
            · have := hQlo' (by omega); omega
            · omega
          exact ext_dong4r3_DC hr hk (2 * (4 * h + 1 - rem) + 1) (Q - (4 * h + 1 - rem))
            (by omega) (Or.inl (by omega))
            (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h from hR, hR]; ring)
        · by_cases h4 : rem ≤ 5 * h + 1
          · have := hQhi' (by omega)
            exact ext_dong4r3_CB hr hk (2 * (rem - 4 * h - 2) + 1) (Q - (rem - 4 * h - 2))
              (by omega)
              (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h from hR, hR]; ring)
          · by_cases h5 : rem ≤ 7 * h + 2
            · exact mem_sub_co (hF (7 * h + 2 - rem) (by omega)) (hC (5 * h + k - 3 - Q) (by omega))
                (by rw [← hdiv, hL]; dsimp only [c]; rw [hR]; ring)
            · have := hQhi' (by omega)
              exact ext_dong4r3_DC hr hk (2 * (8 * h + 3 - rem)) (Q + 1 - (8 * h + 3 - rem))
                (by omega) (Or.inl (by omega))
                (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h from hR, hR]; ring)
  · have hR : R = 2 * h + 1 := by omega
    have hh : 0 ≤ h := by omega
    have hc : c = 8 * h + 7 := by omega
    have hlo : c * h + 7 * h + 7 ≤ c * Q + rem := by nlinarith
    have hhi : c * Q + rem ≤ c * (5 * h + k - 1) + 7 * h + 4 := by nlinarith
    have hQlo : h ≤ Q := by nlinarith
    have hQlo' : rem ≤ 7 * h + 6 → h + 1 ≤ Q := fun h' ↦ by nlinarith
    have hQhi : Q ≤ 5 * h + k - 1 := by nlinarith
    have hQhi' : 7 * h + 5 ≤ rem → Q ≤ 5 * h + k - 2 := fun h' ↦ by nlinarith
    by_cases h1 : rem ≤ h
    · have := hQlo' (by omega)
      exact ext_dong4r3_CB hr hk (2 * rem) (Q - rem) (by omega)
        (by rw [← hdiv]; dsimp only [c, R]; ring)
    · by_cases h2 : rem ≤ 3 * h + 2
      · have := hQlo' (by omega)
        exact mem_sub_co (hF (3 * h + 2 - rem) (by omega)) (hC (5 * h + k - Q) (by omega))
          (by rw [← hdiv, hL]; dsimp only [c]; rw [hR]; ring)
      · by_cases h3 : rem ≤ 4 * h + 3
        · have := hQlo' (by omega)
          exact ext_dong4r3_DC hr hk (2 * (4 * h + 3 - rem) + 1) (Q - (4 * h + 3 - rem))
            (by omega) (Or.inl (by omega))
            (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h + 1 from hR, hR]; ring)
        · by_cases h4 : rem ≤ 5 * h + 4
          · have := hQlo' (by omega)
            exact ext_dong4r3_CB hr hk (2 * (rem - 4 * h - 4) + 1) (Q - (rem - 4 * h - 4))
              (by omega)
              (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h + 1 from hR, hR]; ring)
          · by_cases h5 : rem ≤ 7 * h + 5
            · exact mem_sub_co (hC (Q - h) (by omega)) (hA (7 * h + 5 - rem) (by omega))
                (by rw [← hdiv]; dsimp only [c]; rw [hR]; ring)
            · have := hQhi' (by omega)
              have hQv : 0 ≤ Q + 1 - (8 * h + 7 - rem) := by
                by_cases h61 : rem = 7 * h + 6
                · have := hQlo' (by omega); omega
                · omega
              exact ext_dong4r3_DC hr hk (2 * (8 * h + 7 - rem)) (Q + 1 - (8 * h + 7 - rem))
                (by omega) (Or.inl (by omega))
                (by rw [← hdiv]; dsimp only [c]; rw [show (r : ℤ) = 2 * h + 1 from hR, hR]; ring)

/-- For `1 ≤ r` and `1 ≤ k`, `dong4r3Spacings r k` is hole-free over its aperture. -/
theorem isHoleFree_dong4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsHoleFree (sensorFinset (dong4r3Spacings r k)) (aperture (dong4r3Spacings r k)) := by
  refine holeFree_of_pos (fun _ ↦ one_le_of_mem_dong4r3Spacings) fun x hx1 hx2 ↦ ?_
  rw [aperture_dong4r3 hr hk] at hx2
  by_cases h1 : x ≤ 2 * (r : ℤ) ^ 2 + 3 * r + 1
  · exact cov_small_dong4r3 hr hk hx1 h1
  · by_cases h2 : apDong4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 2) ≤ x
    · exact cov_large_dong4r3 hr hk h2 (by simpa [apDong4r3] using hx2)
    · exact cov_mid_dong4r3 hr hk (by omega) (by omega)

/-- Restricted and general uDOF `(2N^2 + 2N - 2k^2 + 16k - 39) / 3` of `dong4r3Spacings r k`
(`1 ≤ r, 1 ≤ k, N = 6r + k`). -/
theorem uDOF_dong4r3 {r N : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    (uDOF (aperture (dong4r3Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 + 2 * (N : ℚ) - 2 * (k : ℚ) ^ 2 + 16 * (k : ℚ) - 39) / 3 ∧
      generalUDOF (sensorFinset (dong4r3Spacings r k)) = uDOF (aperture (dong4r3Spacings r k)) := by
  have hR : (1 : ℤ) ≤ (r : ℤ) := by omega
  have hL : 0 ≤ aperture (dong4r3Spacings r k) := by rw [aperture_dong4r3 hr hk]; nlinarith
  refine ⟨?_, generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩ (isHoleFree_dong4r3 hr hk) hL⟩
  rw [aperture_dong4r3 hr hk, uDOF_def, show (N : ℚ) = 6 * r + k by exact_mod_cast hN]
  push_cast; ring

/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `dong4r3Spacings r k` (`3 ≤ r`). -/
theorem weight_dong4r3 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (dong4r3Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (dong4r3Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (dong4r3Spacings r k)) 3 = 2 * r - 4 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey (dong4r3Spacings r k)
    (L := List.replicate r 1)
    (M := List.replicate r (2 * (r : ℤ) + 2) ++
      List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
      List.replicate (r + 1) (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1])
    (R := List.replicate r 1) (by simp [dong4r3Spacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_dong4r3Spacings) (by simp) (fun x hx ↦ by simp at hx; omega)
  rw [w1, w2, w3]; simp [List.count_replicate]; omega

/-! ### 4. Nested Array — NA (Pal–Vaidyanathan 2010; Table I, Row 10, Lines 333–341) -/

/-- Second-order Nested Array (NA) spacing list with `m = N / 2`:
`\{1^m, (m+1)^{m-1}\}` for even `N`, and `\{1^m, (m+1)^m\}` for odd `N`. -/
def naSpacings (N : ℕ) : List ℤ :=
  let m := N / 2
  List.replicate m 1 ++ List.replicate (if N % 2 = 0 then m - 1 else m) ((m : ℤ) + 1)

theorem naSpacings_def (N : ℕ) : naSpacings N =
    List.replicate (N / 2) 1 ++
      List.replicate (if N % 2 = 0 then N / 2 - 1 else N / 2) (((N / 2 : ℕ) : ℤ) + 1) := by rfl

/-- Every spacing in `naSpacings N` is at least `1`. -/
theorem one_le_of_mem_naSpacings {N : ℕ} {x : ℤ} (hx : x ∈ naSpacings N) : 1 ≤ x := by
  simp [naSpacings] at hx; omega

/-- `naSpacings N` has `N` distinct sensor positions when `2 ≤ N`. -/
theorem card_sensorFinset_na {N : ℕ} (hN : 2 ≤ N) :
    (sensorFinset (naSpacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_naSpacings), naSpacings_def]
  split_ifs <;> simp <;> omega

/-- Closed-form aperture of `naSpacings N` when `2 ≤ N`. -/
theorem aperture_na {N : ℕ} (hN : 2 ≤ N) :
    aperture (naSpacings N) =
      if N % 2 = 0 then ((N / 2 : ℕ) : ℤ) ^ 2 + ((N / 2 : ℕ) : ℤ) - 1
      else ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * ((N / 2 : ℕ) : ℤ) := by
  rw [naSpacings_def]; split_ifs <;>
    simp only [aperture_append, aperture_replicate,
      show ((N / 2 - 1 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 1 by omega] <;> ring

/-- For `2 ≤ N`, `naSpacings N` is hole-free over its aperture. -/
theorem isHoleFree_na {N : ℕ} (hN : 2 ≤ N) :
    IsHoleFree (sensorFinset (naSpacings N)) (aperture (naSpacings N)) := by
  refine holeFree_of_pos (fun _ ↦ one_le_of_mem_naSpacings) fun x hx1 hx2 ↦ ?_
  rw [aperture_na hN] at hx2; rw [naSpacings_def]
  set m : ℕ := N / 2; set K : ℕ := if N % 2 = 0 then m - 1 else m
  have hK : (K : ℤ) = if N % 2 = 0 then (m : ℤ) - 1 else (m : ℤ) := by
    dsimp only [K]; split_ifs <;> omega
  set D := List.replicate m (1 : ℤ) ++ List.replicate K ((m : ℤ) + 1)
  have hA : ∀ a : ℤ, 0 ≤ a → a ≤ (m : ℤ) → a ∈ sensorFinset D := fun a ha0 ha1 ↦
    mem_block_eq [] m 1 (List.replicate K ((m : ℤ) + 1)) (by simp [D]) a a ha0 ha1 (by simp)
  have hB : ∀ b : ℤ, 0 ≤ b → b ≤ (K : ℤ) → (m : ℤ) + ((m : ℤ) + 1) * b ∈ sensorFinset D :=
    fun b hb0 hb1 ↦ mem_block_eq (List.replicate m 1) K ((m : ℤ) + 1) [] (by simp [D]) b _ hb0 hb1
      (by simp)
  set M : ℤ := (m : ℤ) + 1; set q := x / M; set r := x % M
  have hdiv := Int.mul_ediv_add_emod x M
  have hr0 := Int.emod_nonneg x (by omega : M ≠ 0)
  have hrm := Int.emod_lt_of_pos x (by omega : 0 < M)
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have hqK : q ≤ (K : ℤ) := by
    dsimp only [M] at hdiv hr0 hrm ⊢; rw [hK]; split_ifs at hx2 ⊢ <;> nlinarith
  exact mem_sub_co (hB q hq0 hqK) (hA ((m : ℤ) - r) (by omega) (by omega)) (by linarith)

/-- Restricted and general uDOF of `naSpacings N` (`2 ≤ N`): `N^2 / 2 + N - 1` (even `N`) and
`N^2 / 2 + N - 1 / 2` (odd `N`). -/
theorem uDOF_na {N : ℕ} (hN : 2 ≤ N) :
    (uDOF (aperture (naSpacings N)) : ℚ) =
        (if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1
        else (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 / 2) ∧
      generalUDOF (sensorFinset (naSpacings N)) = uDOF (aperture (naSpacings N)) := by
  have hm1 : (1 : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by omega
  have hap := aperture_na hN
  exact uDOF_even_odd_of_isHoleFree (fun m ↦ m ^ 2 + m - 1) (fun m ↦ m ^ 2 + 2 * m)
    (isHoleFree_na hN) hap (by rw [hap]; split_ifs <;> nlinarith)
    (fun _ hNq ↦ by push_cast; rw [hNq]; ring) (fun _ hNq ↦ by push_cast; rw [hNq]; ring)

/-- Repaired exact weights `(N / 2, N / 2 - 1, N / 2 - 2)` of `naSpacings N` for `6 ≤ N`. -/
theorem weight_na {N : ℕ} (hN : 6 ≤ N) :
    weight (sensorFinset (naSpacings N)) 1 = N / 2 ∧
      weight (sensorFinset (naSpacings N)) 2 = N / 2 - 1 ∧
      weight (sensorFinset (naSpacings N)) 3 = N / 2 - 2 := by
  obtain ⟨w1, w2, w3⟩ := weights_one_block_ge4 (t := N / 2)
    (M := List.replicate (if N % 2 = 0 then N / 2 - 1 else N / 2) (((N / 2 : ℕ) : ℤ) + 1))
    rfl (fun _ ↦ one_le_of_mem_naSpacings) (by split_ifs <;> simp <;> omega)
    (fun x hx ↦ by simp at hx; omega)
  exact ⟨w1, w2, w3⟩

/-- Counterexample to Table I row 10 (NA, lines 338–341) for even `N`: at `N = 6` and `N = 10`,
`w(2) = N / 2 - 1 ≠ (N - 1) / 2 - 1` and `w(3) = N / 2 - 2 ≠ (N - 1) / 2 - 2`. -/
theorem counterexample_na_even_weights :
    (weight (sensorFinset (naSpacings 6)) 2 = 2 ∧
      weight (sensorFinset (naSpacings 6)) 2 ≠ (6 - 1) / 2 - 1 ∧
      weight (sensorFinset (naSpacings 6)) 3 = 1 ∧
      weight (sensorFinset (naSpacings 6)) 3 ≠ (6 - 1) / 2 - 2) ∧
    (weight (sensorFinset (naSpacings 10)) 2 = 4 ∧
      weight (sensorFinset (naSpacings 10)) 2 ≠ (10 - 1) / 2 - 1 ∧
      weight (sensorFinset (naSpacings 10)) 3 = 3 ∧
      weight (sensorFinset (naSpacings 10)) 3 ≠ (10 - 1) / 2 - 2) := by
  have h6 := weight_na (N := 6) (by decide)
  have h10 := weight_na (N := 10) (by decide)
  omega

/-! ### 5. Improved Nested Array — INA (Yang 2016; Table I, Row 11, Lines 342–350) -/

/-- Improved Nested Array (INA) spacing list with `m = N / 2`:
`\{1^{m-1}, (m+1)^{m-1}, m\}` for even `N`, and `\{1^{m-1}, (m+1)^m, m\}` for odd `N`. -/
def inaSpacings (N : ℕ) : List ℤ :=
  let m := N / 2
  List.replicate (m - 1) 1 ++ List.replicate (if N % 2 = 0 then m - 1 else m) ((m : ℤ) + 1) ++
    [(m : ℤ)]

theorem inaSpacings_def (N : ℕ) : inaSpacings N =
    List.replicate (N / 2 - 1) 1 ++
      List.replicate (if N % 2 = 0 then N / 2 - 1 else N / 2) (((N / 2 : ℕ) : ℤ) + 1) ++
      [((N / 2 : ℕ) : ℤ)] := by rfl

/-- Every spacing in `inaSpacings N` is at least `1` when `2 ≤ N`. -/
theorem one_le_of_mem_inaSpacings {N : ℕ} (hN : 2 ≤ N) {x : ℤ} (hx : x ∈ inaSpacings N) :
    1 ≤ x := by simp [inaSpacings] at hx; omega

/-- `inaSpacings N` has `N` distinct sensor positions when `2 ≤ N`. -/
theorem card_sensorFinset_ina {N : ℕ} (hN : 2 ≤ N) :
    (sensorFinset (inaSpacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_inaSpacings hN), inaSpacings_def]
  split_ifs <;> simp <;> omega

/-- Closed-form aperture of `inaSpacings N` when `2 ≤ N`. -/
theorem aperture_ina {N : ℕ} (hN : 2 ≤ N) :
    aperture (inaSpacings N) =
      if N % 2 = 0 then ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * ((N / 2 : ℕ) : ℤ) - 2
      else ((N / 2 : ℕ) : ℤ) ^ 2 + 3 * ((N / 2 : ℕ) : ℤ) - 1 := by
  rw [inaSpacings_def]; split_ifs <;>
    simp only [aperture_append, aperture_replicate, aperture_cons, aperture_nil,
      show ((N / 2 - 1 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 1 by omega] <;> ring

/-- For `4 ≤ N`, `inaSpacings N` is hole-free over its aperture. -/
theorem isHoleFree_ina {N : ℕ} (hN : 4 ≤ N) :
    IsHoleFree (sensorFinset (inaSpacings N)) (aperture (inaSpacings N)) := by
  refine holeFree_of_pos (fun _ ↦ one_le_of_mem_inaSpacings (by omega)) fun x hx1 hx2 ↦ ?_
  rw [aperture_ina (by omega)] at hx2; rw [inaSpacings_def]
  set m : ℕ := N / 2; set K : ℕ := if N % 2 = 0 then m - 1 else m
  have hm : 2 ≤ m := by omega
  have hK : (K : ℤ) = if N % 2 = 0 then (m : ℤ) - 1 else (m : ℤ) := by
    dsimp only [K]; split_ifs <;> omega
  set D := List.replicate (m - 1) (1 : ℤ) ++ List.replicate K ((m : ℤ) + 1) ++ [(m : ℤ)]
  set S := sensorFinset D
  have hA : ∀ a : ℤ, 0 ≤ a → a ≤ (m : ℤ) - 1 → a ∈ S := fun a ha0 ha1 ↦
    mem_block_eq [] (m - 1) 1 (List.replicate K ((m : ℤ) + 1) ++ [(m : ℤ)])
      (by simp [D, List.append_assoc]) a a ha0 (by omega) (by simp)
  have hB : ∀ b : ℤ, 0 ≤ b → b ≤ (K : ℤ) → ((m : ℤ) - 1) + ((m : ℤ) + 1) * b ∈ S := fun b hb0 hb1 ↦
    mem_block_eq (List.replicate (m - 1) 1) K ((m : ℤ) + 1) [(m : ℤ)] rfl b _ hb0 hb1
      (by simp only [List.sum_replicate, nsmul_eq_mul,
        show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]; ring)
  have hL_mem : ((m : ℤ) - 1) + ((m : ℤ) + 1) * (K : ℤ) + (m : ℤ) ∈ S := by
    have hsum : D.sum = ((m : ℤ) - 1) + ((m : ℤ) + 1) * (K : ℤ) + (m : ℤ) := by
      simp only [D, List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul,
        show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]; ring
    exact hsum ▸ sum_mem_sensorFinset D
  set M : ℤ := (m : ℤ) + 1; set q := x / M; set r := x % M
  have hdiv := Int.mul_ediv_add_emod x M
  have hr0 := Int.emod_nonneg x (by omega : M ≠ 0)
  have hrm := Int.emod_lt_of_pos x (by omega : 0 < M)
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have hL_eq : ((m : ℤ) - 1) + M * (K : ℤ) + (m : ℤ) =
      if N % 2 = 0 then (m : ℤ) ^ 2 + 2 * (m : ℤ) - 2 else (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1 := by
    rw [hK]; dsimp only [M]; split_ifs <;> ring
  rw [← hL_eq] at hx2
  by_cases hqK : q ≤ (K : ℤ)
  · by_cases hr_top : r = (m : ℤ)
    · exact mem_sub_co hL_mem (hB ((K : ℤ) - q) (by omega) (by omega))
        (by dsimp only [M] at *; linarith)
    · exact mem_sub_co (hB q hq0 hqK) (hA ((m : ℤ) - 1 - r) (by omega) (by omega))
        (by dsimp only [M] at *; linarith)
  · have hqEq : q = (K : ℤ) + 1 := by dsimp only [M] at *; nlinarith
    have hr_ub : r ≤ (m : ℤ) - 2 := by dsimp only [M] at *; nlinarith
    exact mem_sub_co hL_mem (hA ((m : ℤ) - 2 - r) (by omega) (by omega))
      (by dsimp only [M] at *; nlinarith)

/-- Restricted and general uDOF of `inaSpacings N` (`4 ≤ N`): `N^2 / 2 + 2N - 3` (even `N`) and
`N^2 / 2 + 2N - 7 / 2` (odd `N`). -/
theorem uDOF_ina {N : ℕ} (hN : 4 ≤ N) :
    (uDOF (aperture (inaSpacings N)) : ℚ) =
        (if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + 2 * (N : ℚ) - 3
        else (N : ℚ) ^ 2 / 2 + 2 * (N : ℚ) - 7 / 2) ∧
      generalUDOF (sensorFinset (inaSpacings N)) = uDOF (aperture (inaSpacings N)) := by
  have hm2 : (2 : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by omega
  have hap := aperture_ina (by omega : 2 ≤ N)
  exact uDOF_even_odd_of_isHoleFree (fun m ↦ m ^ 2 + 2 * m - 2) (fun m ↦ m ^ 2 + 3 * m - 1)
    (isHoleFree_ina hN) hap (by rw [hap]; split_ifs <;> nlinarith)
    (fun _ hNq ↦ by push_cast; rw [hNq]; ring) (fun _ hNq ↦ by push_cast; rw [hNq]; ring)

/-- Exact co-array weights `(N / 2 - 1, N / 2 - 2, N / 2 - 3)` of `inaSpacings N` (`8 ≤ N`). -/
theorem weight_ina {N : ℕ} (hN : 8 ≤ N) :
    weight (sensorFinset (inaSpacings N)) 1 = N / 2 - 1 ∧
      weight (sensorFinset (inaSpacings N)) 2 = N / 2 - 2 ∧
      weight (sensorFinset (inaSpacings N)) 3 = N / 2 - 3 := by
  have hpos : ∀ x ∈ inaSpacings N, 1 ≤ x := fun _ hx ↦ one_le_of_mem_inaSpacings (by omega) hx
  obtain ⟨w1, w2, w3⟩ := weights_one_block_ge4 (t := N / 2 - 1)
    (M := List.replicate (if N % 2 = 0 then N / 2 - 1 else N / 2) (((N / 2 : ℕ) : ℤ) + 1) ++
      [((N / 2 : ℕ) : ℤ)])
    (by simp [inaSpacings, List.append_assoc]) hpos (by simp)
    (fun x hx ↦ by simp at hx; omega)
  exact ⟨w1, w2, w3⟩

/-! ### 6. Augmented Nested Array II — ANAI-2 (Liu–Vaidyanathan 2017; Table I, Row 13) -/

/-- Augmented Nested Array II (ANAI-2) spacing list verbatim from Table I row 13 (lines 358–361),
with `q = N / 4` and `m = 2 * q`. -/
def anai2Spacings (N : ℕ) : List ℤ :=
  let q := N / 4
  let m : ℤ := 2 * (q : ℤ)
  if N % 4 = 0 then
    [1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate (2 * q - 1) (m + 1) ++
      List.replicate (q - 1) 2
  else if N % 4 = 1 then
    [1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate (2 * q) (m + 1) ++
      List.replicate (q - 1) 2
  else if N % 4 = 2 then
    [1] ++ List.replicate q 2 ++ List.replicate (2 * q) (m + 1) ++ [1] ++ List.replicate (q - 1) 2
  else
    [1] ++ List.replicate q 2 ++ List.replicate (2 * q + 1) (m + 1) ++ [1] ++
      List.replicate (q - 1) 2

theorem anai2Spacings_def (N : ℕ) : anai2Spacings N =
    let q := N / 4
    let m : ℤ := 2 * (q : ℤ)
    if N % 4 = 0 then
      [1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate (2 * q - 1) (m + 1) ++
        List.replicate (q - 1) 2
    else if N % 4 = 1 then
      [1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate (2 * q) (m + 1) ++
        List.replicate (q - 1) 2
    else if N % 4 = 2 then
      [1] ++ List.replicate q 2 ++ List.replicate (2 * q) (m + 1) ++ [1] ++
        List.replicate (q - 1) 2
    else
      [1] ++ List.replicate q 2 ++ List.replicate (2 * q + 1) (m + 1) ++ [1] ++
        List.replicate (q - 1) 2 := by rfl

/-- Every spacing in `anai2Spacings N` is at least `1`. -/
theorem one_le_of_mem_anai2Spacings {N : ℕ} {x : ℤ} (hx : x ∈ anai2Spacings N) : 1 ≤ x := by
  rw [anai2Spacings_def] at hx; dsimp only at hx; split_ifs at hx <;> (simp at hx; omega)

/-- `anai2Spacings N` has `N` distinct sensor positions whenever `8 ≤ N`. -/
theorem card_sensorFinset_anai2 {N : ℕ} (hN : 8 ≤ N) :
    (sensorFinset (anai2Spacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_anai2Spacings), anai2Spacings_def]
  dsimp only; split_ifs <;> simp <;> omega

/-- Closed-form aperture of `anai2Spacings N` for `8 ≤ N` by residue class of `N` modulo `4`. -/
theorem aperture_anai2 {N : ℕ} (hN : 8 ≤ N) :
    let q : ℤ := (N / 4 : ℕ)
    aperture (anai2Spacings N) =
      if N % 4 = 0 then 4 * q ^ 2 + 4 * q - 3
      else if N % 4 = 1 then 4 * q ^ 2 + 6 * q - 2
      else if N % 4 = 2 then 4 * q ^ 2 + 6 * q
      else 4 * q ^ 2 + 8 * q + 1 := by
  dsimp only; rw [anai2Spacings_def]; dsimp only
  have hq1 : ((N / 4 - 1 : ℕ) : ℤ) = ((N / 4 : ℕ) : ℤ) - 1 := by omega
  have h2q1 : ((2 * (N / 4) - 1 : ℕ) : ℤ) = 2 * ((N / 4 : ℕ) : ℤ) - 1 := by omega
  split_ifs <;>
    simp only [aperture_append, aperture_replicate, aperture_cons, aperture_nil, hq1, h2q1] <;>
    push_cast <;> ring

private theorem isHoleFree_anai2_lo {q K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) :
    let m : ℤ := 2 * (q : ℤ)
    let D := [1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate K (m + 1) ++
      List.replicate (q - 1) 2
    IsHoleFree (sensorFinset D) (aperture D) := by
  intro m D; have hpos : ∀ x ∈ D, 1 ≤ x := fun x hx ↦ by simp [D, m] at hx; omega
  refine holeFree_of_pos hpos fun x hx1 hx2 ↦ ?_
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hap : aperture D = (m + 1) * (K : ℤ) + 2 * m - 2 := by
    simp only [D, aperture_append, aperture_replicate, aperture_cons, aperture_nil, hq1, m]; ring
  rw [hap] at hx2; set S := sensorFinset D
  have h0 : 0 ∈ S := zero_mem_sensorFinset D
  have hO : ∀ a : ℤ, 0 ≤ a → a ≤ (q : ℤ) - 1 → 1 + 2 * a ∈ S := fun a ha0 ha1 ↦
    mem_block_eq [1] (q - 1) 2 ([1] ++ List.replicate K (m + 1) ++ List.replicate (q - 1) 2)
      (by simp [D, List.append_assoc]) a _ ha0 (by omega) (by simp)
  have hC : ∀ t : ℤ, 0 ≤ t → t ≤ (K : ℤ) → m + (m + 1) * t ∈ S := fun t ht0 ht1 ↦
    mem_block_eq ([1] ++ List.replicate (q - 1) 2 ++ [1]) K (m + 1) (List.replicate (q - 1) 2)
      (by simp [D, List.append_assoc]) t _ ht0 ht1 (by simp [hq1, m]; ring)
  have hR : ∀ b : ℤ, 0 ≤ b → b ≤ (q : ℤ) - 1 → m + (m + 1) * (K : ℤ) + 2 * b ∈ S := fun b hb0 hb1 ↦
    mem_block_eq ([1] ++ List.replicate (q - 1) 2 ++ [1] ++ List.replicate K (m + 1)) (q - 1) 2 []
      (by simp [D, List.append_assoc]) b _ hb0 (by omega) (by simp [hq1, m]; ring)
  set M : ℤ := m + 1; set t := x / M; set s := x % M
  have hdiv := Int.mul_ediv_add_emod x M
  have hs0 := Int.emod_nonneg x (by omega : M ≠ 0)
  have hsM := Int.emod_lt_of_pos x (by omega : 0 < M)
  have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega) (by omega)
  by_cases htK : t ≤ (K : ℤ)
  · by_cases hs_zero : s = 0
    · exact mem_sub_co (hC t ht0 htK) (hC 0 le_rfl (by omega)) (by dsimp only [M] at *; linarith)
    · by_cases hs_top : s = m
      · exact mem_sub_co (hC t ht0 htK) h0 (by dsimp only [M] at *; linarith)
      · by_cases hodd : s % 2 = 1
        · have hs2 : 2 * ((m - 1 - s) / 2) = m - 1 - s := by dsimp only [m] at *; omega
          exact mem_sub_co (hC t ht0 htK) (hO ((m - 1 - s) / 2) (by omega) (by omega))
            (by dsimp only [M, m] at *; linarith)
        · have hs2 : 2 * (s / 2) = s := by omega
          exact mem_sub_co (hR (s / 2) (by omega) (by omega))
            (hC ((K : ℤ) - t) (by omega) (by omega)) (by dsimp only [M, m] at *; nlinarith)
  · have htEq : t = (K : ℤ) + 1 := by dsimp only [M, m] at *; nlinarith
    have hs_ub : s ≤ m - 3 := by dsimp only [M, m] at *; nlinarith
    by_cases hodd : s % 2 = 1
    · have hs2 : 2 * ((s + 1) / 2) = s + 1 := by omega
      exact mem_sub_co (hR ((s + 1) / 2) (by omega) (by omega)) h0
        (by dsimp only [M, m] at *; nlinarith)
    · have hs2 : 2 * (s / 2) = s := by omega
      exact mem_sub_co (hR (s / 2 + 1) (by omega) (by omega)) (hO 0 le_rfl (by omega))
        (by dsimp only [M, m] at *; nlinarith)

private theorem isHoleFree_anai2_hi {q K : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) :
    let m : ℤ := 2 * (q : ℤ)
    let D := [1] ++ List.replicate q 2 ++ List.replicate K (m + 1) ++ [1] ++
      List.replicate (q - 1) 2
    IsHoleFree (sensorFinset D) (aperture D) := by
  intro m D; have hpos : ∀ x ∈ D, 1 ≤ x := fun x hx ↦ by simp [D, m] at hx; omega
  refine holeFree_of_pos hpos fun x hx1 hx2 ↦ ?_
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hap : aperture D = (m + 1) * ((K : ℤ) + 1) + m - 1 := by
    simp only [D, aperture_append, aperture_replicate, aperture_cons, aperture_nil, hq1, m]; ring
  rw [hap] at hx2; set S := sensorFinset D
  have h0 : 0 ∈ S := zero_mem_sensorFinset D
  have hO : ∀ a : ℤ, 0 ≤ a → a ≤ (q : ℤ) → 1 + 2 * a ∈ S := fun a ha0 ha1 ↦
    mem_block_eq [1] q 2 (List.replicate K (m + 1) ++ [1] ++ List.replicate (q - 1) 2)
      (by simp [D, List.append_assoc]) a _ ha0 ha1 (by simp)
  have hC : ∀ t : ℤ, 0 ≤ t → t ≤ (K : ℤ) → (m + 1) + (m + 1) * t ∈ S := fun t ht0 ht1 ↦
    mem_block_eq ([1] ++ List.replicate q 2) K (m + 1) ([1] ++ List.replicate (q - 1) 2)
      (by simp [D, List.append_assoc]) t _ ht0 ht1 (by simp [m]; ring)
  have hR : ∀ b : ℤ, 0 ≤ b → b ≤ (q : ℤ) - 1 → (m + 1) * ((K : ℤ) + 1) + 1 + 2 * b ∈ S :=
    fun b hb0 hb1 ↦ mem_block_eq ([1] ++ List.replicate q 2 ++ List.replicate K (m + 1) ++ [1])
      (q - 1) 2 [] (by simp [D, List.append_assoc]) b _ hb0 (by omega) (by simp [m]; ring)
  set M : ℤ := m + 1; set t := x / M; set s := x % M
  have hdiv := Int.mul_ediv_add_emod x M
  have hs0 := Int.emod_nonneg x (by omega : M ≠ 0)
  have hsM := Int.emod_lt_of_pos x (by omega : 0 < M)
  have ht0 : 0 ≤ t := Int.ediv_nonneg (by omega) (by omega)
  by_cases htK : t ≤ (K : ℤ)
  · by_cases hs_zero : s = 0
    · exact mem_sub_co (hC t ht0 htK) (hC 0 le_rfl (by omega)) (by dsimp only [M] at *; linarith)
    · by_cases hodd : s % 2 = 1
      · have hs2 : 2 * ((s - 1) / 2) = s - 1 := by omega
        exact mem_sub_co (hR ((s - 1) / 2) (by omega) (by omega))
          (hC ((K : ℤ) - t) (by omega) (by omega)) (by dsimp only [M, m] at *; nlinarith)
      · have hs2 : 2 * ((m - s) / 2) = m - s := by dsimp only [m] at *; omega
        exact mem_sub_co (hC t ht0 htK) (hO ((m - s) / 2) (by omega) (by omega))
          (by dsimp only [M, m] at *; linarith)
  · have htEq : t = (K : ℤ) + 1 := by dsimp only [M, m] at *; nlinarith
    have hs_ub : s ≤ m - 1 := by dsimp only [M, m] at *; nlinarith
    by_cases hs_zero : s = 0
    · exact mem_sub_co (hC (K : ℤ) (by omega) le_rfl) h0 (by dsimp only [M, m] at *; nlinarith)
    · by_cases hodd : s % 2 = 1
      · have hs2 : 2 * ((s - 1) / 2) = s - 1 := by omega
        exact mem_sub_co (hR ((s - 1) / 2) (by omega) (by omega)) h0
          (by dsimp only [M, m] at *; nlinarith)
      · have hs2 : 2 * (s / 2) = s := by omega
        exact mem_sub_co (hR (s / 2) (by omega) (by omega)) (hO 0 le_rfl (by omega))
          (by dsimp only [M, m] at *; nlinarith)

/-- For `8 ≤ N`, `anai2Spacings N` is hole-free over its aperture across all four residue classes
modulo `4`. -/
theorem isHoleFree_anai2 {N : ℕ} (hN : 8 ≤ N) :
    IsHoleFree (sensorFinset (anai2Spacings N)) (aperture (anai2Spacings N)) := by
  rw [anai2Spacings_def]; dsimp only
  split_ifs
  · exact isHoleFree_anai2_lo (q := N / 4) (K := 2 * (N / 4) - 1) (by omega) (by omega)
  · exact isHoleFree_anai2_lo (q := N / 4) (K := 2 * (N / 4)) (by omega) (by omega)
  · exact isHoleFree_anai2_hi (q := N / 4) (K := 2 * (N / 4)) (by omega) (by omega)
  · exact isHoleFree_anai2_hi (q := N / 4) (K := 2 * (N / 4) + 1) (by omega) (by omega)

/-- Exact restricted and general uDOF of `anai2Spacings N` (`8 ≤ N`):
`N^2 / 2 + 2N - 5` (`N ≡ 0 mod 4`), `N^2 / 2 + 2N - 11 / 2` (`N ≡ 1 mod 4`),
`N^2 / 2 + N - 3` (`N ≡ 2 mod 4`), and `N^2 / 2 + N - 9 / 2` (`N ≡ 3 mod 4`). -/
theorem uDOF_anai2 {N : ℕ} (hN : 8 ≤ N) :
    (uDOF (aperture (anai2Spacings N)) : ℚ) =
        (if N % 4 = 0 then (N : ℚ) ^ 2 / 2 + 2 * (N : ℚ) - 5
        else if N % 4 = 1 then (N : ℚ) ^ 2 / 2 + 2 * (N : ℚ) - 11 / 2
        else if N % 4 = 2 then (N : ℚ) ^ 2 / 2 + (N : ℚ) - 3
        else (N : ℚ) ^ 2 / 2 + (N : ℚ) - 9 / 2) ∧
      generalUDOF (sensorFinset (anai2Spacings N)) = uDOF (aperture (anai2Spacings N)) := by
  have hap := aperture_anai2 hN; dsimp only at hap
  have hq2 : (2 : ℤ) ≤ ((N / 4 : ℕ) : ℤ) := by omega
  have hL : 0 ≤ aperture (anai2Spacings N) := by rw [hap]; split_ifs <;> nlinarith
  refine ⟨?_, generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩ (isHoleFree_anai2 hN) hL⟩
  rw [uDOF_def, hap]
  have hdiv : 4 * (N / 4) + N % 4 = N := Nat.div_add_mod N 4
  generalize N / 4 = q at hdiv ⊢
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with h | h | h | h
  · have hNq : (N : ℚ) = 4 * (q : ℚ) := by exact_mod_cast (show (N : ℤ) = 4 * (q : ℤ) by omega)
    simp only [h, ↓reduceIte]; push_cast; rw [hNq]; ring
  · have hNq : (N : ℚ) = 4 * (q : ℚ) + 1 := by
      exact_mod_cast (show (N : ℤ) = 4 * (q : ℤ) + 1 by omega)
    simp only [h, ↓reduceIte]; push_cast; rw [hNq]; ring
  · have hNq : (N : ℚ) = 4 * (q : ℚ) + 2 := by
      exact_mod_cast (show (N : ℤ) = 4 * (q : ℤ) + 2 by omega)
    simp only [h, ↓reduceIte]; push_cast; rw [hNq]; ring
  · have hNq : (N : ℚ) = 4 * (q : ℚ) + 3 := by
      exact_mod_cast (show (N : ℤ) = 4 * (q : ℤ) + 3 by omega)
    simp only [h]; push_cast; rw [hNq]; ring

/-- Counterexamples to Table I row 13 (ANAI-2, lines 360–362) uDOF for `N ≡ 2, 3 (mod 4)`:
at `N = 10`, `generalUDOF = 57 ≠ 65 = 10^2 / 2 + 2·10 - 5`;
at `N = 11`, `generalUDOF = 67 ≠ 77 = 11^2 / 2 + 2·11 - 11 / 2`. -/
theorem counterexample_anai2_mod4_two_three :
    (generalUDOF (sensorFinset (anai2Spacings 10)) : ℚ) = 57 ∧
      (generalUDOF (sensorFinset (anai2Spacings 10)) : ℚ) ≠
        (10 : ℚ) ^ 2 / 2 + 2 * 10 - 5 ∧
      (generalUDOF (sensorFinset (anai2Spacings 11)) : ℚ) = 67 ∧
      (generalUDOF (sensorFinset (anai2Spacings 11)) : ℚ) ≠
        (11 : ℚ) ^ 2 / 2 + 2 * 11 - 11 / 2 := by
  obtain ⟨hu10, hg10⟩ := uDOF_anai2 (N := 10) (by decide)
  obtain ⟨hu11, hg11⟩ := uDOF_anai2 (N := 11) (by decide)
  rw [hg10, hg11]; norm_num at hu10 hu11; rw [hu10, hu11]; norm_num

private theorem anai2_left_lo_counts (k : ℕ) (hk : 1 ≤ k) :
    let L := (1 : ℤ) :: (List.replicate k 2 ++ [1])
    L.count 1 = 2 ∧ L.count 2 = k ∧ L.count 3 = 0 ∧ countAdjPairs 1 1 L = 0 ∧
      countAdjPairs 1 2 L = 1 ∧ countAdjPairs 2 1 L = 1 ∧ countAdjTriples 1 1 1 L = 0 := by
  intro L
  have hp : ∀ a b : ℤ, countAdjPairs a b L =
      (if 1 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 2 = b then k - 1 else 0) +
        (if 2 = a ∧ 1 = b then 1 else 0) := fun a b ↦ by
    dsimp only [L]
    rw [countAdjPairs_cons_replicate_append a b 1 2 hk,
      countAdjPairs_replicate_append a b 2 hk, countAdjPairs_cons_cons,
      countAdjPairs_singleton]; omega
  have ht : countAdjTriples 1 1 1 L = 0 := by
    have hsub : ∀ {X : List ℤ}, countAdjPairs 1 1 X = 0 → countAdjTriples 1 1 1 X = 0 := by
      intro X hX; induction X with
      | nil => simp
      | cons x rest ih =>
        rcases rest with _ | ⟨y, _ | ⟨z, rest'⟩⟩
        · simp
        · simp
        · rw [countAdjPairs_cons_cons, Nat.add_eq_zero_iff] at hX
          rw [countAdjTriples_cons_cons_cons, ih hX.2, add_zero, ite_eq_right_iff]
          rintro ⟨rfl, rfl, _⟩; simp at hX
    exact hsub (by simpa using hp 1 1)
  refine ⟨by simp [L, List.count_replicate], by simp [L],
    by simp [L, List.count_replicate], by simpa using hp 1 1, by simpa using hp 1 2,
    by simpa using hp 2 1, ht⟩

private theorem anai2_one_rep2_counts (k : ℕ) (hk : 1 ≤ k) :
    let L := (1 : ℤ) :: List.replicate k 2
    L.count 1 = 1 ∧ L.count 2 = k ∧ L.count 3 = 0 ∧ countAdjPairs 1 1 L = 0 ∧
      countAdjPairs 1 2 L = 1 ∧ countAdjPairs 2 1 L = 0 ∧ countAdjTriples 1 1 1 L = 0 := by
  intro L
  have hp : ∀ a b : ℤ, countAdjPairs a b L =
      (if 1 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 2 = b then k - 1 else 0) := fun a b ↦ by
    dsimp only [L]
    rw [countAdjPairs_cons_replicate a b 1 2 hk, countAdjPairs_replicate]
  have ht : countAdjTriples 1 1 1 L = 0 := by
    have hsub : ∀ {X : List ℤ}, countAdjPairs 1 1 X = 0 → countAdjTriples 1 1 1 X = 0 := by
      intro X hX; induction X with
      | nil => simp
      | cons x rest ih =>
        rcases rest with _ | ⟨y, _ | ⟨z, rest'⟩⟩
        · simp
        · simp
        · rw [countAdjPairs_cons_cons, Nat.add_eq_zero_iff] at hX
          rw [countAdjTriples_cons_cons_cons, ih hX.2, add_zero, ite_eq_right_iff]
          rintro ⟨rfl, rfl, _⟩; simp at hX
    exact hsub (by simpa using hp 1 1)
  refine ⟨by simp [L, List.count_replicate], by simp [L],
    by simp [L, List.count_replicate], by simpa using hp 1 1, by simpa using hp 1 2,
    by simpa using hp 2 1, ht⟩

/-- Exact co-array weights `(2, w(2), 2)` of `anai2Spacings N` for `8 ≤ N`, matching Table I row 13
(lines 362–368). -/
theorem weight_anai2 {N : ℕ} (hN : 8 ≤ N) :
    weight (sensorFinset (anai2Spacings N)) 1 = 2 ∧
      weight (sensorFinset (anai2Spacings N)) 2 =
        (if N % 4 ≤ 1 then N / 2 - 2 else (N - 2) / 2 - 1) ∧
      weight (sensorFinset (anai2Spacings N)) 3 = 2 := by
  have hpos : ∀ x ∈ anai2Spacings N, 1 ≤ x := fun _ ↦ one_le_of_mem_anai2Spacings
  set q := N / 4; have hq : 2 ≤ q := by omega
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with h | h | h | h
  · obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey (anai2Spacings N)
      (L := (1 : ℤ) :: (List.replicate (q - 1) 2 ++ [1]))
      (M := List.replicate (2 * q - 1) (2 * (q : ℤ) + 1)) (R := List.replicate (q - 1) 2)
      (by simp [anai2Spacings, q, h, List.append_assoc]) hpos (by simp; omega)
      (fun x hx ↦ by simp at hx; omega)
    obtain ⟨c1, c2, c3, p11, p12, p21, t111⟩ := anai2_left_lo_counts (q - 1) (by omega)
    rw [w1, w2, w3, c1, c2, c3, p11, p12, p21, t111]
    simp only [h, show (0 : ℕ) ≤ 1 by decide, ↓reduceIte, List.count_replicate,
      countAdjPairs_replicate, countAdjTriples_replicate]; simp; omega
  · obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey (anai2Spacings N)
      (L := (1 : ℤ) :: (List.replicate (q - 1) 2 ++ [1]))
      (M := List.replicate (2 * q) (2 * (q : ℤ) + 1)) (R := List.replicate (q - 1) 2)
      (by simp [anai2Spacings, q, h, List.append_assoc]) hpos (by simp; omega)
      (fun x hx ↦ by simp at hx; omega)
    obtain ⟨c1, c2, c3, p11, p12, p21, t111⟩ := anai2_left_lo_counts (q - 1) (by omega)
    rw [w1, w2, w3, c1, c2, c3, p11, p12, p21, t111]
    simp only [h, show (1 : ℕ) ≤ 1 by decide, ↓reduceIte, List.count_replicate,
      countAdjPairs_replicate, countAdjTriples_replicate]; simp; omega
  · obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey (anai2Spacings N)
      (L := (1 : ℤ) :: List.replicate q 2) (M := List.replicate (2 * q) (2 * (q : ℤ) + 1))
      (R := (1 : ℤ) :: List.replicate (q - 1) 2)
      (by simp [anai2Spacings, q, h, List.append_assoc]) hpos (by simp; omega)
      (fun x hx ↦ by simp at hx; omega)
    obtain ⟨c1L, c2L, c3L, p11L, p12L, p21L, t111L⟩ := anai2_one_rep2_counts q (by omega)
    obtain ⟨c1R, c2R, c3R, p11R, p12R, p21R, t111R⟩ := anai2_one_rep2_counts (q - 1) (by omega)
    rw [w1, w2, w3, c1L, c2L, c3L, p11L, p12L, p21L, t111L,
      c1R, c2R, c3R, p11R, p12R, p21R, t111R]
    simp only [h, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte]; exact ⟨trivial, by omega, trivial⟩
  · obtain ⟨w1, w2, w3⟩ := weights_split_mid_survey (anai2Spacings N)
      (L := (1 : ℤ) :: List.replicate q 2) (M := List.replicate (2 * q + 1) (2 * (q : ℤ) + 1))
      (R := (1 : ℤ) :: List.replicate (q - 1) 2)
      (by simp [anai2Spacings, q, h, List.append_assoc]) hpos (by simp)
      (fun x hx ↦ by simp at hx; omega)
    obtain ⟨c1L, c2L, c3L, p11L, p12L, p21L, t111L⟩ := anai2_one_rep2_counts q (by omega)
    obtain ⟨c1R, c2R, c3R, p11R, p12R, p21R, t111R⟩ := anai2_one_rep2_counts (q - 1) (by omega)
    rw [w1, w2, w3, c1L, c2L, c3L, p11L, p12L, p21L, t111L,
      c1R, c2R, c3R, p11R, p12R, p21R, t111R]
    simp only [h, show ¬ (3 : ℕ) ≤ 1 by decide, ↓reduceIte]; exact ⟨trivial, by omega, trivial⟩

/-! ### 7. MISC `N ∈ {8, 9, 10, 11}` Weight Boundary Cases & Table I Small-`r` Counterexamples -/

private theorem concrete_misc_props {N : ℕ} {D P : List ℤ} {L : ℤ}
    (hD : miscSpacings N = D) (hpos : ∀ x ∈ D, 1 ≤ x) (hcard : D.length + 1 = N)
    (hP : positionsOfSpacings D = P) (hap : aperture D = L)
    (hcov : ∀ i ∈ List.range L.toNat, ∃ u ∈ P, ∃ v ∈ P, u - v = (i : ℤ) + 1)
    (hw1 : D.count 1 = 1) (hw2 : D.count 2 + countAdjPairs 1 1 D = 2 * (N / 4) - 2)
    (hw3 : D.count 3 + countAdjPairs 1 2 D + countAdjPairs 2 1 D + countAdjTriples 1 1 1 D = 2) :
    (sensorFinset (miscSpacings N)).card = N ∧
      IsHoleFree (sensorFinset (miscSpacings N)) L ∧
      aperture (miscSpacings N) = L ∧
      weight (sensorFinset (miscSpacings N)) 1 = 1 ∧
      weight (sensorFinset (miscSpacings N)) 2 = 2 * (N / 4) - 2 ∧
      weight (sensorFinset (miscSpacings N)) 3 = 2 := by
  rw [hD, card_sensorFinset_of_one_le hpos, weight_sensorFinset_one hpos,
    weight_sensorFinset_two hpos, weight_sensorFinset_three hpos]
  refine ⟨hcard, ?_, hap, hw1, hw2, hw3⟩
  rw [← hap]
  refine holeFree_of_pos hpos fun x hx1 hx2 ↦ ?_
  rw [hap] at hx2
  obtain ⟨u, hu, v, hv, huv⟩ := hcov (x - 1).toNat (List.mem_range.mpr (by omega))
  exact mem_sub_co (by rw [sensorFinset_def, hP]; exact List.mem_toFinset.mpr hu)
    (by rw [sensorFinset_def, hP]; exact List.mem_toFinset.mpr hv) (by omega)

/-- At `N = 9`, `miscSpacings 9` has `9` sensors, is hole-free with aperture `29` (`uDOF = 59`),
and achieves weights `(1, 2, 2)` (confirming the `N = 9` branch `\omega(3) = 2` in Table I). -/
theorem weight_misc_nine :
    (sensorFinset (miscSpacings 9)).card = 9 ∧
      IsHoleFree (sensorFinset (miscSpacings 9)) 29 ∧
      weight (sensorFinset (miscSpacings 9)) 1 = 1 ∧
      weight (sensorFinset (miscSpacings 9)) 2 = 2 ∧
      weight (sensorFinset (miscSpacings 9)) 3 = 2 := by
  obtain ⟨hc, hHF, _, hw1, hw2, hw3⟩ := concrete_misc_props (N := 9)
    (D := [1, 3, 6, 6, 6, 2, 3, 2]) (P := [0, 1, 4, 10, 16, 22, 24, 27, 29]) (L := 29)
    (by simp [miscSpacings_def]) (by decide) rfl (by simp [positionsOfSpacings_def])
    (by simp [aperture_def]) (by decide) (by simp) (by simp) (by simp)
  exact ⟨hc, hHF, hw1, hw2, hw3⟩

/-- Counterexample to Table I row 14 (`MISC`, line 370) stating `w(3) = 1` for all `N ≠ 9`:
at `N = 8, 10, 11`, `P = 2⌊N / 4⌋ + 2 = 6` gives `P - 3 = 3`, so `miscSpacings N` is genuinely
hole-free with `N` sensors, matches Table I's uDOF, `w(1)`, and `w(2)`, yet has `w(3) = 2 ≠ 1`. -/
theorem counterexample_misc_weight3 :
    ((sensorFinset (miscSpacings 8)).card = 8 ∧
      IsHoleFree (sensorFinset (miscSpacings 8)) (aperture (miscSpacings 8)) ∧
      (uDOF (aperture (miscSpacings 8)) : ℚ) = miscNominalUDOF 8 ∧
      weight (sensorFinset (miscSpacings 8)) 3 = 2 ∧
      weight (sensorFinset (miscSpacings 8)) 3 ≠ 1) ∧
    ((sensorFinset (miscSpacings 10)).card = 10 ∧
      IsHoleFree (sensorFinset (miscSpacings 10)) (aperture (miscSpacings 10)) ∧
      (uDOF (aperture (miscSpacings 10)) : ℚ) = miscNominalUDOF 10 ∧
      weight (sensorFinset (miscSpacings 10)) 3 = 2 ∧
      weight (sensorFinset (miscSpacings 10)) 3 ≠ 1) ∧
    ((sensorFinset (miscSpacings 11)).card = 11 ∧
      IsHoleFree (sensorFinset (miscSpacings 11)) (aperture (miscSpacings 11)) ∧
      (uDOF (aperture (miscSpacings 11)) : ℚ) = miscNominalUDOF 11 ∧
      weight (sensorFinset (miscSpacings 11)) 3 = 2 ∧
      weight (sensorFinset (miscSpacings 11)) 3 ≠ 1) := by
  obtain ⟨hc8, hHF8, hap8, _, _, hw8⟩ := concrete_misc_props (N := 8)
    (D := [1, 3, 6, 6, 2, 3, 2]) (P := [0, 1, 4, 10, 16, 18, 21, 23]) (L := 23)
    (by simp [miscSpacings_def]) (by decide) rfl (by simp [positionsOfSpacings_def])
    (by simp [aperture_def]) (by decide) (by simp) (by simp) (by simp)
  obtain ⟨hc10, hHF10, hap10, _, _, hw10⟩ := concrete_misc_props (N := 10)
    (D := [1, 3, 6, 6, 6, 6, 2, 3, 2]) (P := [0, 1, 4, 10, 16, 22, 28, 30, 33, 35]) (L := 35)
    (by simp [miscSpacings_def]) (by decide) rfl (by simp [positionsOfSpacings_def])
    (by simp [aperture_def]) (by decide) (by simp) (by simp) (by simp)
  obtain ⟨hc11, hHF11, hap11, _, _, hw11⟩ := concrete_misc_props (N := 11)
    (D := [1, 3, 6, 6, 6, 6, 6, 2, 3, 2]) (P := [0, 1, 4, 10, 16, 22, 28, 34, 36, 39, 41]) (L := 41)
    (by simp [miscSpacings_def]) (by decide) rfl (by simp [positionsOfSpacings_def])
    (by simp [aperture_def]) (by decide) (by simp) (by simp) (by simp)
  refine ⟨⟨hc8, hap8.symm ▸ hHF8, ?_, hw8, by omega⟩,
    ⟨hc10, hap10.symm ▸ hHF10, ?_, hw10, by omega⟩,
    ⟨hc11, hap11.symm ▸ hHF11, ?_, hw11, by omega⟩⟩
  · rw [hap8, uDOF_def, miscNominalUDOF_def]; norm_num
  · rw [hap10, uDOF_def, miscNominalUDOF_def]; norm_num
  · rw [hap11, uDOF_def, miscNominalUDOF_def]; norm_num

private theorem weight3_of_concrete {D E : List ℤ} {w : ℕ} (hD : D = E)
    (hpos : ∀ x ∈ E, 1 ≤ x)
    (hw : E.count 3 + countAdjPairs 1 2 E + countAdjPairs 2 1 E + countAdjTriples 1 1 1 E = w) :
    weight (sensorFinset D) 3 = w := by rw [hD, weight_sensorFinset_three hpos, hw]

/-- Counterexamples showing the sharpness of small-`r` weight thresholds in Table I rows 1, 4, 5,
6, and 8 (lines 316, 327–329, 331): isolated transition spacings (`r + 1`, `2r - 1`, `r`) equal `3`
at `r = 2` (Wichmann, Dong `(4r+3)`-Type-10, Linebarger `(4r)`-Type-93) and `r = 3` (Linebarger
`(4r+1)`-Type-93 and Dong `(4r+1)`-Type2-10, `N = 18`), raising `w(3)` by `1` above the printed
asymptotic formula. -/
theorem counterexample_table1_small_r_weights :
    (weight (sensorFinset (wichmannSpacings 2)) 3 = 1 ∧
      weight (sensorFinset (wichmannSpacings 2)) 3 ≠ 2 * 2 - 4) ∧
    (weight (sensorFinset (dong4r3Spacings 2 1)) 3 = 1 ∧
      weight (sensorFinset (dong4r3Spacings 2 1)) 3 ≠ 2 * 2 - 4) ∧
    (weight (sensorFinset (linebarger4rSpacings 2 0)) 3 = 3 ∧
      weight (sensorFinset (linebarger4rSpacings 2 0)) 3 ≠ 2) ∧
    (weight (sensorFinset (linebarger4r1Spacings 3 0)) 3 = 3 ∧
      weight (sensorFinset (linebarger4r1Spacings 3 0)) 3 ≠ 2 * 3 - 4) ∧
    (weight (sensorFinset (dong4r1Type2Spacings 3 0)) 3 = 3 ∧
      weight (sensorFinset (dong4r1Type2Spacings 3 0)) 3 ≠ 2 * 3 - 4) := by
  have hwW := weight3_of_concrete (D := wichmannSpacings 2)
    (E := [1, 1, 6, 6, 6, 11, 11, 11, 11, 11, 5, 5, 3, 1, 1]) (w := 1)
    (by simp [wichmannSpacings_def, linebarger4r3Spacings_def]) (by decide) (by simp)
  have hwD3 := weight3_of_concrete (D := dong4r3Spacings 2 1)
    (E := [1, 1, 6, 6, 11, 11, 5, 5, 5, 3, 1, 1]) (w := 1)
    (by simp [dong4r3Spacings_def]) (by decide) (by simp)
  have hwL0 := weight3_of_concrete (D := linebarger4rSpacings 2 0)
    (E := [1, 2, 2, 5, 8, 8, 8, 8, 3, 1, 2]) (w := 3)
    (by simp [linebarger4rSpacings_def]) (by decide) (by simp)
  have hwL1 := weight3_of_concrete (D := linebarger4r1Spacings 3 0)
    (E := [1, 1, 1, 7, 7, 7, 13, 13, 13, 13, 13, 6, 6, 3, 1, 1, 1]) (w := 3)
    (by simp [linebarger4r1Spacings_def]) (by decide) (by simp)
  have hwD12 := weight3_of_concrete (D := dong4r1Type2Spacings 3 0)
    (E := [1, 1, 1, 7, 7, 13, 13, 13, 13, 13, 6, 6, 6, 3, 1, 1, 1]) (w := 3)
    (by simp [dong4r1Type2Spacings_def]) (by decide) (by simp)
  exact ⟨⟨hwW, by omega⟩, ⟨hwD3, by omega⟩, ⟨hwL0, by omega⟩, ⟨hwL1, by omega⟩, ⟨hwD12, by omega⟩⟩

end Papers.arxiv_2208_05263

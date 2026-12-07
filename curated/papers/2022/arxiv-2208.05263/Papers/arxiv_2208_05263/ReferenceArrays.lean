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

public import Papers.arxiv_2208_05263.Weights

import Mathlib.Tactic

/-!
# Prior-Art Reference Low-Redundancy Linear Arrays (Table I)

Formalizes the prior-art low-redundancy linear array (LRA) families in Table I
(`\label{table:redundancy thickapprox2}`, lines 327, 328, 330, 331, 332, 351–356, and 370) compared
against the proposed arrays in Remarks 1–2 and Section IV of Shidong Zhang, Zhengchun Zhou, Guolong
Cui, Xiaohu Tang, and Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of
Arrival Estimation" (`arXiv:2208.05263v1`); the `(4r+3)`-Type-93 core (`linebarger4r3Spacings`,
Table I row 3, line 326) is formalized in `Papers.arxiv_2208_05263.ModThreeArrays`.

## Main declarations

- `Papers.arxiv_2208_05263.linebarger4rSpacings`, `linebarger4rPattern`, `uDOF_linebarger4r`,
  `weight_linebarger4r` and `dong4rSpacings`, `dong4rPattern`, `uDOF_dong4r`, `weight_dong4r`:
  `(4r)`-Type-93 and `(4r)`-Type-10 reference families, sensor counts, apertures, nominal uDOFs,
  and co-array weights `\omega(1), \omega(2), \omega(3)`.
- `Papers.arxiv_2208_05263.linebarger4r1Spacings`, `dong4r1Type1Spacings`,
  `dong4r1Type2Spacings`, `linebarger4r1Pattern`, `dong4r1Type1Pattern`, `dong4r1Type2Pattern`,
  `uDOF_linebarger4r1`, `uDOF_dong4r1Type1`, `uDOF_dong4r1Type2`, `weight_linebarger4r1`,
  `weight_dong4r1Type1`, `weight_dong4r1Type2`: `(4r+1)`-Type-93, `(4r+1)`-Type1-10, and
  `(4r+1)`-Type2-10 reference families.
- `Papers.arxiv_2208_05263.snaSpacings`, `snaNominalUDOF`, `uDOF_sna`, `weight_sna`,
  `miscSpacings`, `miscPattern`, `miscNominalUDOF`, `uDOF_misc`, `uDOF_misc_cases`, `weight_misc`:
  second-order super nested array (SNA) and maximum inter-element spacing constraint (MISC)
  reference families.

## Source correspondence

- Table I (`\label{table:redundancy thickapprox2}`, row 5, `(4r)`-Type-93, line 328):
  `linebarger4rSpacings`, `linebarger4rPattern`, `isIshiguroDongPattern_linebarger4r`,
  `card_sensorFinset_linebarger4r`, `aperture_linebarger4r`, `uDOF_linebarger4r`,
  `weight_linebarger4r`.
- Table I (`\label{table:redundancy thickapprox2}`, row 9, `(4r)`-Type-10, line 332):
  `dong4rSpacings`, `dong4rPattern`, `isIshiguroDongPattern_dong4r`, `card_sensorFinset_dong4r`,
  `aperture_dong4r`, `uDOF_dong4r`, `weight_dong4r`.
- Table I (`\label{table:redundancy thickapprox2}`, rows 4, 7, 8, `(4r+1)`-Type-93,
  `(4r+1)`-Type1-10, `(4r+1)`-Type2-10, lines 327, 330, 331): `linebarger4r1Spacings`,
  `dong4r1Type1Spacings`, `dong4r1Type2Spacings`, `linebarger4r1Pattern`, `dong4r1Type1Pattern`,
  `dong4r1Type2Pattern`, `uDOF_linebarger4r1`, `uDOF_dong4r1Type1`, `uDOF_dong4r1Type2`,
  `weight_linebarger4r1`, `weight_dong4r1Type1`, `weight_dong4r1Type2`.
- Table I (`\label{table:redundancy thickapprox2}`, rows 12 and 14, SNA and MISC, lines 351–356
  and 370): `snaSpacings`, `snaNominalUDOF`, `card_sensorFinset_sna`, `aperture_sna`, `uDOF_sna`,
  `weight_sna`, `miscSpacings`, `miscPattern`, `miscNominalUDOF`, `isIshiguroDongPattern_misc`,
  `card_sensorFinset_misc`, `aperture_misc`, `uDOF_misc`, `uDOF_misc_cases`, `weight_misc`.

## Formalization Notes

- In `arXiv:2208.05263v1`, Table I (`\label{table:redundancy thickapprox2}`, row 7,
  `(4r+1)`-Type1-10, line 330) prints `w(1) = 2r - 1`, whereas the spacing pattern
  `\{1^r, 2r, 1, (2r+1)^{r-1}, (4r+1)^{2r+k-1}, (2r)^{r-1}, r + 1, 1^{r-1}\}` has
  `r + 1 + (r - 1) = 2r` unit spacings (`weight_dong4r1Type1` for `r ≥ 3`,
  `counterexample_dong4r1Type1_weights`).
-/

public section

namespace Papers.arxiv_2208_05263

private theorem countAdjTriples_one_eq_zero_of_pairs {D : List ℤ}
    (hp : countAdjPairs 1 1 D = 0) : countAdjTriples 1 1 1 D = 0 := by
  induction D with
  | nil => simp
  | cons x rest ih =>
    rcases rest with _ | ⟨y, _ | ⟨z, rest'⟩⟩
    · simp
    · simp
    · rw [countAdjPairs_cons_cons, Nat.add_eq_zero_iff] at hp
      rw [countAdjTriples_cons_cons_cons, ih hp.2, add_zero, ite_eq_right_iff]
      rintro ⟨rfl, rfl, _⟩; simp at hp
private theorem countAdj_eq_zero_of_two_le {D : List ℤ} (h2 : ∀ x ∈ D, 2 ≤ x) :
    D.count 1 = 0 ∧ countAdjPairs 1 1 D = 0 ∧ countAdjPairs 1 2 D = 0 ∧
      countAdjPairs 2 1 D = 0 ∧ countAdjTriples 1 1 1 D = 0 := by
  have hp : ∀ a b : ℤ, (a = 1 ∨ b = 1) → countAdjPairs a b D = 0 := fun a b hab ↦ by
    induction D with
    | nil => simp
    | cons x rest ih =>
      rcases rest with _ | ⟨y, rest'⟩
      · simp
      · have := h2 x List.mem_cons_self; have := h2 y (List.mem_cons_of_mem x List.mem_cons_self)
        rw [countAdjPairs_cons_cons, ih fun z hz ↦ h2 z (List.mem_cons_of_mem x hz)]
        rcases hab with rfl | rfl <;> (split_ifs <;> omega)
  have h11 := hp 1 1 (Or.inl rfl)
  exact ⟨List.count_eq_zero.mpr fun hm ↦ by have := h2 1 hm; omega, h11, hp 1 2 (Or.inl rfl),
    hp 2 1 (Or.inr rfl), countAdjTriples_one_eq_zero_of_pairs h11⟩
private theorem pairs_ge4 {a b : ℤ} (ha : a ≤ 3) {M R : List ℤ} (hM : ∀ x ∈ M, 4 ≤ x) :
    countAdjPairs a b (M ++ R) = countAdjPairs a b R := by
  induction M with
  | nil => rfl
  | cons m M' ih =>
    have := hM m List.mem_cons_self
    rw [List.cons_append, ← ih fun x hx ↦ hM x (List.mem_cons_of_mem m hx)]
    cases M' ++ R <;> simp only [countAdjPairs_singleton, countAdjPairs_nil,
      countAdjPairs_cons_cons]; split_ifs <;> omega
private theorem triples_ge4 {a b c : ℤ} (ha : a ≤ 3) {M R : List ℤ} (hM : ∀ x ∈ M, 4 ≤ x) :
    countAdjTriples a b c (M ++ R) = countAdjTriples a b c R := by
  induction M with
  | nil => rfl
  | cons m M' ih =>
    have := hM m List.mem_cons_self
    rw [List.cons_append, ← ih fun x hx ↦ hM x (List.mem_cons_of_mem m hx)]
    rcases M' ++ R with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [countAdjTriples_singleton,
      countAdjTriples_nil, countAdjTriples_pair, countAdjTriples_cons_cons_cons]
    split_ifs <;> omega
private theorem countAdj_mid_ge4 {M : List ℤ} (hM_ne : M ≠ []) (hM : ∀ x ∈ M, 4 ≤ x) {a b c : ℤ}
    (L R : List ℤ) (ha : a ≤ 3 := by omega) (hb : b ≤ 3 := by omega) (hc : c ≤ 3 := by omega) :
    countAdjPairs a b (L ++ M ++ R) = countAdjPairs a b L + countAdjPairs a b R ∧
      countAdjTriples a b c (L ++ M ++ R) = countAdjTriples a b c L + countAdjTriples a b c R := by
  rcases M with _ | ⟨m, M'⟩
  · contradiction
  · have hm := hM m List.mem_cons_self
    have hpR : countAdjPairs a b (m :: (M' ++ R)) = countAdjPairs a b R := pairs_ge4 ha hM
    have htR : countAdjTriples a b c (m :: (M' ++ R)) = countAdjTriples a b c R := triples_ge4 ha hM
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
private theorem weights_split_mid (D : List ℤ) {L M R : List ℤ} (hD : D = L ++ M ++ R)
    (hpos : ∀ x ∈ D, 1 ≤ x) (hM_ne : M ≠ []) (hM_ge : ∀ x ∈ M, 4 ≤ x) :
    weight (sensorFinset D) 1 = L.count 1 + R.count 1 ∧
      weight (sensorFinset D) 2 = L.count 2 + R.count 2 +
        countAdjPairs 1 1 L + countAdjPairs 1 1 R ∧
      weight (sensorFinset D) 3 = L.count 3 + R.count 3 + countAdjPairs 1 2 L +
        countAdjPairs 1 2 R + countAdjPairs 2 1 L + countAdjPairs 2 1 R +
        countAdjTriples 1 1 1 L + countAdjTriples 1 1 1 R := by
  rw [hD] at hpos ⊢
  have hcnt : ∀ {d : ℤ}, d ≤ 3 → M.count d = 0 := fun hd ↦
    List.count_eq_zero.mpr fun hmem ↦ by have := hM_ge _ hmem; omega
  obtain ⟨hp11, ht111⟩ := countAdj_mid_ge4 hM_ne hM_ge (a := 1) (b := 1) (c := 1) L R
  have hp12 := (countAdj_mid_ge4 hM_ne hM_ge (a := 1) (b := 2) (c := 1) L R).1
  have hp21 := (countAdj_mid_ge4 hM_ne hM_ge (a := 2) (b := 1) (c := 1) L R).1
  refine ⟨?_, ?_, ?_⟩
  · rw [weight_sensorFinset_one hpos, List.count_append, List.count_append, hcnt (by omega)]; omega
  · rw [weight_sensorFinset_two hpos, List.count_append, List.count_append, hcnt (by omega), hp11]
    omega
  · rw [weight_sensorFinset_three hpos, List.count_append, List.count_append, hcnt (by omega),
      hp12, hp21, ht111]; omega
private theorem weights_split_two_mids (D : List ℤ) {L M₁ M₂ R : List ℤ} {c : ℤ}
    (hD : D = L ++ M₁ ++ ([c] ++ M₂ ++ R)) (hpos : ∀ x ∈ D, 1 ≤ x) (hM₁_ne : M₁ ≠ [])
    (hM₁_ge : ∀ x ∈ M₁, 4 ≤ x) (hM₂_ne : M₂ ≠ []) (hM₂_ge : ∀ x ∈ M₂, 4 ≤ x) :
    weight (sensorFinset D) 1 = L.count 1 + (if c = 1 then 1 else 0) + R.count 1 ∧
      weight (sensorFinset D) 2 = L.count 2 + (if c = 2 then 1 else 0) + R.count 2 +
        countAdjPairs 1 1 L + countAdjPairs 1 1 R ∧
      weight (sensorFinset D) 3 = L.count 3 + (if c = 3 then 1 else 0) + R.count 3 +
        countAdjPairs 1 2 L + countAdjPairs 1 2 R + countAdjPairs 2 1 L + countAdjPairs 2 1 R +
        countAdjTriples 1 1 1 L + countAdjTriples 1 1 1 R := by
  have hc : ∀ {d : ℤ}, d ≤ 3 → M₂.count d = 0 := fun hd ↦
    List.count_eq_zero.mpr fun h ↦ by have := hM₂_ge _ h; omega
  obtain ⟨w1, w2, w3⟩ := weights_split_mid D hD hpos hM₁_ne hM₁_ge
  obtain ⟨hp11, ht111⟩ := countAdj_mid_ge4 hM₂_ne hM₂_ge (a := 1) (b := 1) (c := 1) [c] R
  have hp12 := (countAdj_mid_ge4 hM₂_ne hM₂_ge (a := 1) (b := 2) (c := 1) [c] R).1
  have hp21 := (countAdj_mid_ge4 hM₂_ne hM₂_ge (a := 2) (b := 1) (c := 1) [c] R).1
  rw [w1, w2, w3, hp11, hp12, hp21, ht111]
  simp only [List.singleton_append, List.count_cons, List.count_append, hc (by omega : (1 : ℤ) ≤ 3),
    hc (by omega : (2 : ℤ) ≤ 3), hc (by omega : (3 : ℤ) ≤ 3), beq_iff_eq, countAdjPairs_singleton,
    countAdjTriples_singleton]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-! ### 1. Linebarger `(4r)`-Type-93 Array (Table I, Row 5, Line 328) -/

/-- Spacing list `\{1, 2^r, (2r+1)^{r-1}, (4r)^{\max(2r+k,0)}, (2r-1)^{r-1}, 1, 2^{r-1}\}`. -/
def linebarger4rSpacings (r : ℕ) (k : ℤ) : List ℤ :=
  [1] ++ List.replicate r 2 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
    List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
    List.replicate (r - 1) (2 * (r : ℤ) - 1) ++ [1] ++ List.replicate (r - 1) 2
theorem linebarger4rSpacings_def (r : ℕ) (k : ℤ) :
    linebarger4rSpacings r k = [1] ++ List.replicate r 2 ++
      List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
      List.replicate (r - 1) (2 * (r : ℤ) - 1) ++ [1] ++ List.replicate (r - 1) 2 := by rfl
/-- Structured `SpacingPattern` of `linebarger4rSpacings r k` with base `4r`. -/
def linebarger4rPattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨[1] ++ List.replicate r 2 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1), 4 * (r : ℤ),
    (2 * (r : ℤ) + k).toNat, List.replicate (r - 1) (2 * (r : ℤ) - 1) ++ [1] ++
      List.replicate (r - 1) 2⟩
theorem linebarger4rPattern_def (r : ℕ) (k : ℤ) :
    linebarger4rPattern r k = ⟨[1] ++ List.replicate r 2 ++
      List.replicate (r - 1) (2 * (r : ℤ) + 1), 4 * (r : ℤ), (2 * (r : ℤ) + k).toNat,
      List.replicate (r - 1) (2 * (r : ℤ) - 1) ++ [1] ++ List.replicate (r - 1) 2⟩ := by rfl
/-- Flattening `linebarger4rPattern r k` recovers `linebarger4rSpacings r k`. -/
@[simp, grind =] theorem toSpacings_linebarger4rPattern (r : ℕ) (k : ℤ) :
    (linebarger4rPattern r k).toSpacings = linebarger4rSpacings r k := by
  simp [SpacingPattern.toSpacings_def, linebarger4rPattern, linebarger4rSpacings, List.append_assoc]
/-- `linebarger4rPattern r k` satisfies `s_1 + s_2 = 4r - 1` whenever `2 ≤ r`. -/
theorem isIshiguroDongPattern_linebarger4r {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (linebarger4rPattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [linebarger4rPattern]; omega
/-- Every inter-sensor spacing in `linebarger4rSpacings r k` is at least `1` (`2 ≤ r`). -/
theorem one_le_of_mem_linebarger4rSpacings {r : ℕ} {k x : ℤ} (hr : 2 ≤ r)
    (hx : x ∈ linebarger4rSpacings r k) : 1 ≤ x := by simp [linebarger4rSpacings] at hx; omega
/-- `linebarger4rSpacings r k` has `6r + k` distinct sensor positions when `2 ≤ r` and `-3 ≤ k`. -/
theorem card_sensorFinset_linebarger4r {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k) :
    ((sensorFinset (linebarger4rSpacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_linebarger4rSpacings hr)]
  simp [linebarger4rSpacings]; omega
/-- The aperture of `linebarger4rSpacings r k` equals `12r^2 + 4rk` (`2 ≤ r, -3 ≤ k`). -/
theorem aperture_linebarger4r {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k) :
    aperture (linebarger4rSpacings r k) = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k := by
  simp only [linebarger4rSpacings, aperture_append, aperture_replicate, aperture_cons, aperture_nil,
    show ((2 * (r : ℤ) + k).toNat : ℤ) = 2 * r + k by omega,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]; ring
/-- Nominal uDOF `(2N^2 - 2k^2 + 3) / 3` of `linebarger4rSpacings r k` for `2 ≤ r`, `-3 ≤ k`, and
`N = 6r + k`. -/
theorem uDOF_linebarger4r {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -3 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) : (uDOF (aperture (linebarger4rSpacings r k)) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 3) / 3 := by
  rw [aperture_linebarger4r hr hk, uDOF_def, show (N : ℚ) = 6 * r + k by exact_mod_cast hN]
  push_cast; ring
/-- Weights `(2, 2r - 1, 2)` at lags `1, 2, 3` of `linebarger4rSpacings r k` for `3 ≤ r`. -/
theorem weight_linebarger4r {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (linebarger4rSpacings r k)) 1 = 2 ∧
      weight (sensorFinset (linebarger4rSpacings r k)) 2 = 2 * r - 1 ∧
      weight (sensorFinset (linebarger4rSpacings r k)) 3 = 2 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_mid (linebarger4rSpacings r k)
    (L := (1 : ℤ) :: List.replicate r 2) (M := List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
      List.replicate (r - 1) (2 * (r : ℤ) - 1)) (R := 1 :: List.replicate (r - 1) 2)
    (by simp [linebarger4rSpacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_linebarger4rSpacings (by omega)) (by simp; omega)
    (fun x hx ↦ by simp at hx; omega)
  rw [w1, w2, w3]; simp [countAdjPairs_cons_replicate _ _ _ _ (by omega : 1 ≤ r),
    countAdjPairs_cons_replicate _ _ _ _ (by omega : 1 ≤ r - 1),
    countAdjTriples_cons_replicate _ _ _ _ _ (by omega : 2 ≤ r),
    countAdjTriples_cons_replicate _ _ _ _ _ (by omega : 2 ≤ r - 1), List.count_replicate]; omega

/-! ### 2. Dong `(4r)`-Type-10 Array (Table I, Row 9, Line 332) -/

/-- Spacing list `\{1^2, 2^{r-2}, 1, (2r-1)^{r-1}, (4r)^{\max(2r+k,0)}, (2r+1)^{r-2}, 2, 2r+1,
2^{r-1}\}`. -/
def dong4rSpacings (r : ℕ) (k : ℤ) : List ℤ :=
  [1, 1] ++ List.replicate (r - 2) 2 ++ [1] ++ List.replicate (r - 1) (2 * (r : ℤ) - 1) ++
    List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
    List.replicate (r - 2) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) + 1] ++ List.replicate (r - 1) 2
theorem dong4rSpacings_def (r : ℕ) (k : ℤ) :
    dong4rSpacings r k = [1, 1] ++ List.replicate (r - 2) 2 ++ [1] ++
      List.replicate (r - 1) (2 * (r : ℤ) - 1) ++
      List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
      List.replicate (r - 2) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) + 1] ++
      List.replicate (r - 1) 2 := by rfl
/-- Structured `SpacingPattern` of `dong4rSpacings r k` with base `4r`. -/
def dong4rPattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨[1, 1] ++ List.replicate (r - 2) 2 ++ [1] ++ List.replicate (r - 1) (2 * (r : ℤ) - 1),
    4 * (r : ℤ), (2 * (r : ℤ) + k).toNat,
    List.replicate (r - 2) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) + 1] ++ List.replicate (r - 1) 2⟩
theorem dong4rPattern_def (r : ℕ) (k : ℤ) :
    dong4rPattern r k = ⟨[1, 1] ++ List.replicate (r - 2) 2 ++ [1] ++
      List.replicate (r - 1) (2 * (r : ℤ) - 1), 4 * (r : ℤ), (2 * (r : ℤ) + k).toNat,
      List.replicate (r - 2) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) + 1] ++
        List.replicate (r - 1) 2⟩ := by rfl
/-- Flattening `dong4rPattern r k` recovers `dong4rSpacings r k`. -/
@[simp, grind =] theorem toSpacings_dong4rPattern (r : ℕ) (k : ℤ) :
    (dong4rPattern r k).toSpacings = dong4rSpacings r k := by
  simp [SpacingPattern.toSpacings_def, dong4rPattern, dong4rSpacings, List.append_assoc]
/-- `dong4rPattern r k` satisfies `s_1 + s_2 = 4r - 1` whenever `3 ≤ r`. -/
theorem isIshiguroDongPattern_dong4r {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    (dong4rPattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [dong4rPattern]; omega
/-- Every inter-sensor spacing in `dong4rSpacings r k` is at least `1` (`3 ≤ r`). -/
theorem one_le_of_mem_dong4rSpacings {r : ℕ} {k x : ℤ} (hr : 3 ≤ r)
    (hx : x ∈ dong4rSpacings r k) : 1 ≤ x := by simp [dong4rSpacings] at hx; omega
/-- `dong4rSpacings r k` has `6r + k` distinct sensor positions when `3 ≤ r` and `-3 ≤ k`. -/
theorem card_sensorFinset_dong4r {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k) :
    ((sensorFinset (dong4rSpacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_dong4rSpacings hr)]
  simp [dong4rSpacings]; omega
/-- The aperture of `dong4rSpacings r k` equals `12r^2 + 4rk - 1` (`3 ≤ r, -3 ≤ k`). -/
theorem aperture_dong4r {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k) :
    aperture (dong4rSpacings r k) = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k - 1 := by
  simp only [dong4rSpacings, aperture_append, aperture_replicate, aperture_cons, aperture_nil,
    show ((2 * (r : ℤ) + k).toNat : ℤ) = 2 * r + k by omega,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega,
    show ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 by omega]; ring
/-- Nominal uDOF `(2N^2 - 2k^2 - 3) / 3` of `dong4rSpacings r k` for `3 ≤ r`, `-3 ≤ k`, and
`N = 6r + k`. -/
theorem uDOF_dong4r {r N : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -3 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) : (uDOF (aperture (dong4rSpacings r k)) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 - 3) / 3 := by
  rw [aperture_dong4r hr hk, uDOF_def, show (N : ℚ) = 6 * r + k by exact_mod_cast hN]
  push_cast; ring
/-- Weights `(3, 2r - 1, 2)` at lags `1, 2, 3` of `dong4rSpacings r k` for `3 ≤ r`. -/
theorem weight_dong4r {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (dong4rSpacings r k)) 1 = 3 ∧
      weight (sensorFinset (dong4rSpacings r k)) 2 = 2 * r - 1 ∧
      weight (sensorFinset (dong4rSpacings r k)) 3 = 2 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_two_mids (dong4rSpacings r k)
    (L := 1 :: 1 :: (List.replicate (r - 2) 2 ++ [1]))
    (M₁ := List.replicate (r - 1) (2 * (r : ℤ) - 1) ++
      List.replicate (2 * (r : ℤ) + k).toNat (4 * (r : ℤ)) ++
      List.replicate (r - 2) (2 * (r : ℤ) + 1)) (c := 2) (M₂ := [2 * (r : ℤ) + 1])
    (R := List.replicate (r - 1) 2) (by simp [dong4rSpacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_dong4rSpacings hr) (by simp; omega) (fun x hx ↦ by simp at hx; omega)
    (by simp) (fun x hx ↦ by simp at hx; omega)
  have hpL : ∀ a b : ℤ, countAdjPairs a b (1 :: (List.replicate (r - 2) 2 ++ [1])) =
      (if 1 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 2 = b then r - 2 - 1 else 0) +
        (if 2 = a ∧ 1 = b then 1 else 0) := fun a b ↦ by
    rw [countAdjPairs_cons_replicate_append a b 1 2 (by omega),
      countAdjPairs_replicate_append a b 2 (by omega), countAdjPairs_cons_cons,
      countAdjPairs_singleton]; omega
  rw [w1, w2, w3, countAdjTriples_cons_cons_replicate_append 1 1 1 1 1 2 (by omega),
    countAdjTriples_one_eq_zero_of_pairs (by simpa using hpL 1 1)]; simp [List.count_replicate, hpL]
  omega

/-! ### 3. `(4r+1)` Reference Arrays (Table I, Rows 4, 7, 8, Lines 327, 330, 331) -/

/-- Spacing list `\{1^r, (2r+1)^r, (4r+1)^{\max(2r+k-1,0)}, (2r)^{r-1}, r, 1^r\}`. -/
def linebarger4r1Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 1) ++
    List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
    List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1
theorem linebarger4r1Spacings_def (r : ℕ) (k : ℤ) :
    linebarger4r1Spacings r k = List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1 := by rfl
/-- Spacing list `\{1^r, 2r, 1, (2r+1)^{r-1}, (4r+1)^{\max(2r+k-1,0)}, (2r)^{r-1}, r+1,
1^{r-1}\}`. -/
def dong4r1Type1Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ [2 * (r : ℤ), 1] ++ List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
    List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
    List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1
theorem dong4r1Type1Spacings_def (r : ℕ) (k : ℤ) :
    dong4r1Type1Spacings r k = List.replicate r 1 ++ [2 * (r : ℤ), 1] ++
      List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1 := by rfl
/-- Spacing list `\{1^r, (2r+1)^{r-1}, (4r+1)^{\max(2r+k-1,0)}, (2r)^r, r, 1^r\}`. -/
def dong4r1Type2Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
    List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1
theorem dong4r1Type2Spacings_def (r : ℕ) (k : ℤ) :
    dong4r1Type2Spacings r k = List.replicate r 1 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1 := by rfl
/-- Structured `SpacingPattern` of `linebarger4r1Spacings r k` with base `4r + 1`. -/
def linebarger4r1Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 1), 4 * (r : ℤ) + 1,
    (2 * (r : ℤ) + k - 1).toNat, List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ)] ++
      List.replicate r 1⟩
theorem linebarger4r1Pattern_def (r : ℕ) (k : ℤ) :
    linebarger4r1Pattern r k = ⟨List.replicate r 1 ++ List.replicate r (2 * (r : ℤ) + 1),
      4 * (r : ℤ) + 1, (2 * (r : ℤ) + k - 1).toNat,
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1⟩ := by rfl
/-- Structured `SpacingPattern` of `dong4r1Type1Spacings r k` with base `4r + 1`. -/
def dong4r1Type1Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ [2 * (r : ℤ), 1] ++ List.replicate (r - 1) (2 * (r : ℤ) + 1),
    4 * (r : ℤ) + 1, (2 * (r : ℤ) + k - 1).toNat,
    List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩
theorem dong4r1Type1Pattern_def (r : ℕ) (k : ℤ) :
    dong4r1Type1Pattern r k = ⟨List.replicate r 1 ++ [2 * (r : ℤ), 1] ++
      List.replicate (r - 1) (2 * (r : ℤ) + 1), 4 * (r : ℤ) + 1, (2 * (r : ℤ) + k - 1).toNat,
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Structured `SpacingPattern` of `dong4r1Type2Spacings r k` with base `4r + 1`. -/
def dong4r1Type2Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1), 4 * (r : ℤ) + 1,
    (2 * (r : ℤ) + k - 1).toNat, List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1⟩
theorem dong4r1Type2Pattern_def (r : ℕ) (k : ℤ) :
    dong4r1Type2Pattern r k = ⟨List.replicate r 1 ++ List.replicate (r - 1) (2 * (r : ℤ) + 1),
      4 * (r : ℤ) + 1, (2 * (r : ℤ) + k - 1).toNat,
      List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ)] ++ List.replicate r 1⟩ := by rfl
/-- Flattening `linebarger4r1Pattern r k` recovers `linebarger4r1Spacings r k`. -/
@[simp, grind =] theorem toSpacings_linebarger4r1Pattern (r : ℕ) (k : ℤ) :
    (linebarger4r1Pattern r k).toSpacings = linebarger4r1Spacings r k := by
  simp [SpacingPattern.toSpacings_def, linebarger4r1Pattern, linebarger4r1Spacings,
    List.append_assoc]
/-- Flattening `dong4r1Type1Pattern r k` recovers `dong4r1Type1Spacings r k`. -/
@[simp, grind =] theorem toSpacings_dong4r1Type1Pattern (r : ℕ) (k : ℤ) :
    (dong4r1Type1Pattern r k).toSpacings = dong4r1Type1Spacings r k := by
  simp [SpacingPattern.toSpacings_def, dong4r1Type1Pattern, dong4r1Type1Spacings, List.append_assoc]
/-- Flattening `dong4r1Type2Pattern r k` recovers `dong4r1Type2Spacings r k`. -/
@[simp, grind =] theorem toSpacings_dong4r1Type2Pattern (r : ℕ) (k : ℤ) :
    (dong4r1Type2Pattern r k).toSpacings = dong4r1Type2Spacings r k := by
  simp [SpacingPattern.toSpacings_def, dong4r1Type2Pattern, dong4r1Type2Spacings, List.append_assoc]
/-- `linebarger4r1Pattern r k` satisfies `s_1 + s_2 = 4r` whenever `2 ≤ r`. -/
theorem isIshiguroDongPattern_linebarger4r1 {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (linebarger4r1Pattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [linebarger4r1Pattern]; omega
/-- `dong4r1Type1Pattern r k` satisfies `s_1 + s_2 = 4r` whenever `2 ≤ r`. -/
theorem isIshiguroDongPattern_dong4r1Type1 {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (dong4r1Type1Pattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [dong4r1Type1Pattern]; omega
/-- `dong4r1Type2Pattern r k` satisfies `s_1 + s_2 = 4r` whenever `2 ≤ r`. -/
theorem isIshiguroDongPattern_dong4r1Type2 {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (dong4r1Type2Pattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [dong4r1Type2Pattern]; omega
/-- Every inter-sensor spacing in `linebarger4r1Spacings r k` is at least `1` (`2 ≤ r`). -/
theorem one_le_of_mem_linebarger4r1Spacings {r : ℕ} {k x : ℤ} (hr : 2 ≤ r)
    (hx : x ∈ linebarger4r1Spacings r k) : 1 ≤ x := by simp [linebarger4r1Spacings] at hx; omega
/-- Every inter-sensor spacing in `dong4r1Type1Spacings r k` is at least `1` (`2 ≤ r`). -/
theorem one_le_of_mem_dong4r1Type1Spacings {r : ℕ} {k x : ℤ} (hr : 2 ≤ r)
    (hx : x ∈ dong4r1Type1Spacings r k) : 1 ≤ x := by simp [dong4r1Type1Spacings] at hx; omega
/-- Every inter-sensor spacing in `dong4r1Type2Spacings r k` is at least `1` (`2 ≤ r`). -/
theorem one_le_of_mem_dong4r1Type2Spacings {r : ℕ} {k x : ℤ} (hr : 2 ≤ r)
    (hx : x ∈ dong4r1Type2Spacings r k) : 1 ≤ x := by simp [dong4r1Type2Spacings] at hx; omega
/-- `linebarger4r1Spacings r k` has `6r + k` distinct sensor positions (`2 ≤ r, -1 ≤ k`). -/
theorem card_sensorFinset_linebarger4r1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    ((sensorFinset (linebarger4r1Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_linebarger4r1Spacings hr)]
  simp [linebarger4r1Spacings]; omega
/-- `dong4r1Type1Spacings r k` has `6r + k` distinct sensor positions (`2 ≤ r, -1 ≤ k`). -/
theorem card_sensorFinset_dong4r1Type1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    ((sensorFinset (dong4r1Type1Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_dong4r1Type1Spacings hr)]
  simp [dong4r1Type1Spacings]; omega
/-- `dong4r1Type2Spacings r k` has `6r + k` distinct sensor positions (`2 ≤ r, -1 ≤ k`). -/
theorem card_sensorFinset_dong4r1Type2 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    ((sensorFinset (dong4r1Type2Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_dong4r1Type2Spacings hr)]
  simp [dong4r1Type2Spacings]; omega
/-- The aperture of `linebarger4r1Spacings r k` is `12r^2 + 4rk + k - 1` (`2 ≤ r, -1 ≤ k`). -/
theorem aperture_linebarger4r1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    aperture (linebarger4r1Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 1 := by
  simp only [linebarger4r1Spacings, aperture_append, aperture_replicate, aperture_cons,
    aperture_nil, show ((2 * (r : ℤ) + k - 1).toNat : ℤ) = 2 * r + k - 1 by omega,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]; ring
/-- The aperture of `dong4r1Type1Spacings r k` is `12r^2 + 4rk + k - 1` (`2 ≤ r, -1 ≤ k`). -/
theorem aperture_dong4r1Type1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    aperture (dong4r1Type1Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 1 := by
  simp only [dong4r1Type1Spacings, aperture_append, aperture_replicate, aperture_cons,
    aperture_nil, show ((2 * (r : ℤ) + k - 1).toNat : ℤ) = 2 * r + k - 1 by omega,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]; ring
/-- The aperture of `dong4r1Type2Spacings r k` is `12r^2 + 4rk + k - 2` (`2 ≤ r, -1 ≤ k`). -/
theorem aperture_dong4r1Type2 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    aperture (dong4r1Type2Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2 := by
  simp only [dong4r1Type2Spacings, aperture_append, aperture_replicate, aperture_cons,
    aperture_nil, show ((2 * (r : ℤ) + k - 1).toNat : ℤ) = 2 * r + k - 1 by omega,
    show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]; ring
/-- Nominal uDOF `(2N^2 - 2k^2 + 6k - 3) / 3` of `linebarger4r1Spacings r k` for `2 ≤ r`, `-1 ≤ k`,
and `N = 6r + k`. -/
theorem uDOF_linebarger4r1 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) : (uDOF (aperture (linebarger4r1Spacings r k)) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 3) / 3 := by
  rw [aperture_linebarger4r1 hr hk, uDOF_def, show (N : ℚ) = 6 * r + k by exact_mod_cast hN]
  push_cast; ring
/-- Nominal uDOF `(2N^2 - 2k^2 + 6k - 3) / 3` of `dong4r1Type1Spacings r k` for `2 ≤ r`, `-1 ≤ k`,
and `N = 6r + k`. -/
theorem uDOF_dong4r1Type1 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) : (uDOF (aperture (dong4r1Type1Spacings r k)) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 3) / 3 := by
  rw [aperture_dong4r1Type1 hr hk, ← aperture_linebarger4r1 hr hk]
  exact uDOF_linebarger4r1 hr hk hN
/-- Nominal uDOF `(2N^2 - 2k^2 + 6k - 9) / 3` of `dong4r1Type2Spacings r k` for `2 ≤ r`, `-1 ≤ k`,
and `N = 6r + k`. -/
theorem uDOF_dong4r1Type2 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) : (uDOF (aperture (dong4r1Type2Spacings r k)) : ℚ) =
      (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 := by
  rw [aperture_dong4r1Type2 hr hk, uDOF_def, show (N : ℚ) = 6 * r + k by exact_mod_cast hN]
  push_cast; ring
private theorem weights_one_rep_mid (D : List ℤ) {M : List ℤ} {r : ℕ} (hr : 2 ≤ r)
    (hD : D = List.replicate r 1 ++ M ++ List.replicate r 1) (hpos : ∀ x ∈ D, 1 ≤ x)
    (hM_ne : M ≠ []) (hM_ge : ∀ x ∈ M, 4 ≤ x) :
    weight (sensorFinset D) 1 = 2 * r ∧ weight (sensorFinset D) 2 = 2 * r - 2 ∧
      weight (sensorFinset D) 3 = 2 * r - 4 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_mid D hD hpos hM_ne hM_ge
  rw [w1, w2, w3]; simp [List.count_replicate]; omega
/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `linebarger4r1Spacings r k` (`4 ≤ r`). -/
theorem weight_linebarger4r1 {r : ℕ} (hr : 4 ≤ r) (k : ℤ) :
    weight (sensorFinset (linebarger4r1Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (linebarger4r1Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (linebarger4r1Spacings r k)) 3 = 2 * r - 4 := by
  exact weights_one_rep_mid _ (by omega) (M := List.replicate r (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ)])
    (by simp [linebarger4r1Spacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_linebarger4r1Spacings (by omega)) (by simp) (by simp; omega)
/-- Weights `(2r, 2r - 3, 2r - 5)` at lags `1, 2, 3` of `dong4r1Type1Spacings r k` (`3 ≤ r`). -/
theorem weight_dong4r1Type1 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (dong4r1Type1Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (dong4r1Type1Spacings r k)) 2 = 2 * r - 3 ∧
      weight (sensorFinset (dong4r1Type1Spacings r k)) 3 = 2 * r - 5 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_two_mids (dong4r1Type1Spacings r k)
    (L := List.replicate r 1) (M₁ := [2 * (r : ℤ)]) (c := 1)
    (M₂ := List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate (r - 1) (2 * (r : ℤ)) ++ [(r : ℤ) + 1]) (R := List.replicate (r - 1) 1)
    (by simp [dong4r1Type1Spacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_dong4r1Type1Spacings (by omega)) (by simp)
    (fun x hx ↦ by simp at hx; omega) (by simp) (fun x hx ↦ by simp at hx; omega)
  rw [w1, w2, w3]; simp [List.count_replicate]; omega
/-- Counterexamples to Table I row 7 (`(4r+1)`-Type1-10, line 330): `w(1) = 2r ≠ 2r - 1` at
`r = 3, k = 0` (`N = 18`), `r = 4, k = 0` (`N = 24`), and `r = 2, k = 0` (`N = 12`, where also
`w(3) = 1 ≠ 2·2 - 5`). -/
theorem counterexample_dong4r1Type1_weights :
    (weight (sensorFinset (dong4r1Type1Spacings 3 0)) 1 = 6 ∧
      weight (sensorFinset (dong4r1Type1Spacings 3 0)) 1 ≠ 2 * 3 - 1) ∧
    (weight (sensorFinset (dong4r1Type1Spacings 4 0)) 1 = 8 ∧
      weight (sensorFinset (dong4r1Type1Spacings 4 0)) 1 ≠ 2 * 4 - 1) ∧
    (weight (sensorFinset (dong4r1Type1Spacings 2 0)) 1 = 4 ∧
      weight (sensorFinset (dong4r1Type1Spacings 2 0)) 1 ≠ 2 * 2 - 1 ∧
      weight (sensorFinset (dong4r1Type1Spacings 2 0)) 3 = 1 ∧
      (weight (sensorFinset (dong4r1Type1Spacings 2 0)) 3 : ℤ) ≠ 2 * 2 - 5) := by
  have h3 := (weight_dong4r1Type1 (r := 3) le_rfl 0).1
  have h4 := (weight_dong4r1Type1 (r := 4) (by decide) 0).1
  have hD2 : dong4r1Type1Spacings 2 0 = [1, 1, 4, 1, 5, 9, 9, 9, 4, 3, 1] := by
    simp [dong4r1Type1Spacings_def]
  have hpos2 : ∀ x ∈ ([1, 1, 4, 1, 5, 9, 9, 9, 4, 3, 1] : List ℤ), 1 ≤ x := by decide
  have hw21 : weight (sensorFinset (dong4r1Type1Spacings 2 0)) 1 = 4 := by
    rw [hD2, weight_sensorFinset_one hpos2]; simp
  have hw23 : weight (sensorFinset (dong4r1Type1Spacings 2 0)) 3 = 1 := by
    rw [hD2, weight_sensorFinset_three hpos2]; simp
  exact ⟨⟨h3, by omega⟩, ⟨h4, by omega⟩, ⟨hw21, by omega, hw23, by omega⟩⟩
/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `dong4r1Type2Spacings r k` (`4 ≤ r`). -/
theorem weight_dong4r1Type2 {r : ℕ} (hr : 4 ≤ r) (k : ℤ) :
    weight (sensorFinset (dong4r1Type2Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (dong4r1Type2Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (dong4r1Type2Spacings r k)) 3 = 2 * r - 4 := by
  exact weights_one_rep_mid _ (by omega) (M := List.replicate (r - 1) (2 * (r : ℤ) + 1) ++
      List.replicate (2 * (r : ℤ) + k - 1).toNat (4 * (r : ℤ) + 1) ++
      List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ)])
    (by simp [dong4r1Type2Spacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_dong4r1Type2Spacings (by omega)) (by simp) (by simp; omega)

/-! ### 4. Second-Order SNA and MISC Arrays (Table I, Rows 12 & 14, Lines 351–356 and 370) -/

/-- Second-order super nested array spacing list with half-parameter `m = N / 2` for odd `m`. -/
def snaSpacings (N : ℕ) : List ℤ :=
  let m := N / 2
  List.replicate ((m - 1) / 2) 2 ++ [3] ++ List.replicate ((m - 1) / 2) 2 ++
    List.replicate (if N % 2 = 0 then m - 3 else m - 2) ((m : ℤ) + 1) ++ [(m : ℤ), 1]
theorem snaSpacings_def (N : ℕ) :
    snaSpacings N = List.replicate ((N / 2 - 1) / 2) 2 ++ [3] ++
      List.replicate ((N / 2 - 1) / 2) 2 ++
      List.replicate (if N % 2 = 0 then N / 2 - 3 else N / 2 - 2) (((N / 2 : ℕ) : ℤ) + 1) ++
      [((N / 2 : ℕ) : ℤ), 1] := by rfl
/-- Nominal uDOF `N^2 / 2 + N - 1` (even `N`) or `N^2 / 2 + N - 1 / 2` (odd `N`) of the
second-order super nested array. -/
def snaNominalUDOF (N : ℕ) : ℚ :=
  if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 else (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 / 2
theorem snaNominalUDOF_def (N : ℕ) : snaNominalUDOF N =
    if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 else (N : ℚ) ^ 2 / 2 + (N : ℚ) - 1 / 2 := by rfl
/-- Every inter-sensor spacing in `snaSpacings N` is at least `1` when `2 ≤ N`. -/
theorem one_le_of_mem_snaSpacings {N : ℕ} (hN : 2 ≤ N) {x : ℤ} (hx : x ∈ snaSpacings N) :
    1 ≤ x := by simp [snaSpacings] at hx; omega
/-- `snaSpacings N` has `N` distinct sensor positions when `(N / 2) % 2 = 1` and `6 ≤ N`. -/
theorem card_sensorFinset_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    (sensorFinset (snaSpacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_snaSpacings (by omega))]
  simp only [snaSpacings, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]; split_ifs <;> omega
/-- Closed-form aperture of `snaSpacings N` when `(N / 2) % 2 = 1` and `6 ≤ N`. -/
theorem aperture_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    aperture (snaSpacings N) = if N % 2 = 0 then ((N / 2 : ℕ) : ℤ) ^ 2 + ((N / 2 : ℕ) : ℤ) - 1
      else ((N / 2 : ℕ) : ℤ) ^ 2 + 2 * ((N / 2 : ℕ) : ℤ) := by
  have h2h : 2 * (((N / 2 - 1) / 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 1 := by omega
  by_cases he : N % 2 = 0
  · simp only [snaSpacings, he, ↓reduceIte, aperture_append, aperture_replicate, aperture_cons,
      aperture_nil, show ((N / 2 - 3 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 3 by omega]; nlinarith
  · simp only [snaSpacings, he, ↓reduceIte, aperture_append, aperture_replicate, aperture_cons,
      aperture_nil, show ((N / 2 - 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) - 2 by omega]; nlinarith
/-- For `(N / 2) % 2 = 1` and `6 ≤ N`, `uDOF (aperture (snaSpacings N)) = snaNominalUDOF N`. -/
theorem uDOF_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 6 ≤ N) :
    (uDOF (aperture (snaSpacings N)) : ℚ) = snaNominalUDOF N := by
  rw [uDOF_def, aperture_sna hodd hN, snaNominalUDOF_def]
  have hdiv : 2 * (N / 2) + N % 2 = N := Nat.div_add_mod N 2
  generalize N / 2 = m at hdiv ⊢
  by_cases he : N % 2 = 0
  · have hNq : (N : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (show (N : ℤ) = 2 * (m : ℤ) by omega)
    simp only [he, ↓reduceIte]; push_cast; rw [hNq]; ring
  · have hNq : (N : ℚ) = 2 * (m : ℚ) + 1 := by
      exact_mod_cast (show (N : ℤ) = 2 * (m : ℤ) + 1 by omega)
    simp only [he, ↓reduceIte]; push_cast; rw [hNq]; ring
private theorem countAdj_two_three_two (m : ℕ) :
    let S := List.replicate m (2 : ℤ) ++ [3] ++ List.replicate m 2
    S.count 1 = 0 ∧ countAdjPairs 1 1 S = 0 ∧ countAdjPairs 1 2 S = 0 ∧
      countAdjPairs 2 1 S = 0 ∧ countAdjTriples 1 1 1 S = 0 :=
  countAdj_eq_zero_of_two_le fun _ hx ↦ by simp at hx; omega
/-- Exact co-array weights `(1, N / 2 - 1, 1)` of `snaSpacings N` (`(N / 2) % 2 = 1`, `10 ≤ N`). -/
theorem weight_sna {N : ℕ} (hodd : (N / 2) % 2 = 1) (hN : 10 ≤ N) :
    weight (sensorFinset (snaSpacings N)) 1 = 1 ∧
      weight (sensorFinset (snaSpacings N)) 2 = N / 2 - 1 ∧
      weight (sensorFinset (snaSpacings N)) 3 = 1 := by
  obtain ⟨w1, w2, w3⟩ := weights_split_mid (snaSpacings N)
    (L := List.replicate ((N / 2 - 1) / 2) (2 : ℤ) ++ [3] ++ List.replicate ((N / 2 - 1) / 2) 2)
    (M := List.replicate (if N % 2 = 0 then N / 2 - 3 else N / 2 - 2)
      (((N / 2 : ℕ) : ℤ) + 1) ++ [((N / 2 : ℕ) : ℤ)]) (R := [1])
    (by simp [snaSpacings, List.append_assoc]) (fun _ ↦ one_le_of_mem_snaSpacings (by omega))
    (by simp) (fun x hx ↦ by simp at hx; omega)
  obtain ⟨hc1, hp11, hp12, hp21, ht111⟩ := countAdj_two_three_two ((N / 2 - 1) / 2)
  rw [w1, w2, w3, hc1, hp11, hp12, hp21, ht111]; simp [List.count_replicate]; omega

/-- Maximum inter-element spacing constraint (MISC) spacing list
`\{1, P - 3, P^{N - P}, 2^{(P - 4) / 2}, 3, 2^{(P - 4) / 2}\}` with `P = 2 * (N / 4) + 2`. -/
def miscSpacings (N : ℕ) : List ℤ :=
  let P := 2 * (N / 4) + 2
  [1, (P : ℤ) - 3] ++ List.replicate (N - P) (P : ℤ) ++
    List.replicate ((P - 4) / 2) 2 ++ [3] ++ List.replicate ((P - 4) / 2) 2
theorem miscSpacings_def (N : ℕ) :
    miscSpacings N = [1, ((2 * (N / 4) + 2 : ℕ) : ℤ) - 3] ++
      List.replicate (N - (2 * (N / 4) + 2)) ((2 * (N / 4) + 2 : ℕ) : ℤ) ++
      List.replicate ((2 * (N / 4) + 2 - 4) / 2) 2 ++ [3] ++
      List.replicate ((2 * (N / 4) + 2 - 4) / 2) 2 := by rfl
/-- Structured `SpacingPattern` of `miscSpacings N` with base `P = 2 * (N / 4) + 2`. -/
def miscPattern (N : ℕ) : SpacingPattern :=
  let P := 2 * (N / 4) + 2
  ⟨[1, (P : ℤ) - 3], (P : ℤ), N - P,
    List.replicate ((P - 4) / 2) 2 ++ [3] ++ List.replicate ((P - 4) / 2) 2⟩
theorem miscPattern_def (N : ℕ) :
    miscPattern N = ⟨[1, ((2 * (N / 4) + 2 : ℕ) : ℤ) - 3], ((2 * (N / 4) + 2 : ℕ) : ℤ),
      N - (2 * (N / 4) + 2), List.replicate ((2 * (N / 4) + 2 - 4) / 2) 2 ++ [3] ++
        List.replicate ((2 * (N / 4) + 2 - 4) / 2) 2⟩ := by rfl
/-- Flattening `miscPattern N` recovers `miscSpacings N`. -/
@[simp, grind =] theorem toSpacings_miscPattern (N : ℕ) :
    (miscPattern N).toSpacings = miscSpacings N := by
  simp [SpacingPattern.toSpacings_def, miscPattern, miscSpacings, List.append_assoc]
/-- `miscPattern N` satisfies `s_1 + s_2 = 2 * (N / 4) + 1` whenever `12 ≤ N`. -/
theorem isIshiguroDongPattern_misc {N : ℕ} (hN : 12 ≤ N) :
    (miscPattern N).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [miscPattern]; omega
/-- Every inter-sensor spacing in `miscSpacings N` is at least `1` when `12 ≤ N`. -/
theorem one_le_of_mem_miscSpacings {N : ℕ} (hN : 12 ≤ N) {x : ℤ} (hx : x ∈ miscSpacings N) :
    1 ≤ x := by simp [miscSpacings] at hx; omega
/-- `miscSpacings N` has `N` distinct sensor positions whenever `12 ≤ N`. -/
theorem card_sensorFinset_misc {N : ℕ} (hN : 12 ≤ N) :
    (sensorFinset (miscSpacings N)).card = N := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_miscSpacings hN)]
  simp [miscSpacings]; omega
/-- Closed-form nominal uDOF of `miscSpacings N` by residue class of `N` modulo `4`. -/
def miscNominalUDOF (N : ℕ) : ℚ :=
  if N % 4 = 1 then (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 17 / 2
  else if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 9
  else (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 21 / 2
theorem miscNominalUDOF_def (N : ℕ) : miscNominalUDOF N =
    if N % 4 = 1 then (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 17 / 2
    else if N % 2 = 0 then (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 9
    else (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 21 / 2 := by rfl
/-- Closed-form aperture of `miscSpacings N` for `12 ≤ N`. -/
theorem aperture_misc {N : ℕ} (hN : 12 ≤ N) : aperture (miscSpacings N) =
    4 * ((N / 4 : ℕ) : ℤ) ^ 2 + (6 + 2 * ((N % 4 : ℕ) : ℤ)) * ((N / 4 : ℕ) : ℤ) +
      2 * ((N % 4 : ℕ) : ℤ) - 5 := by
  simp only [miscSpacings, aperture_append, aperture_replicate, aperture_cons, aperture_nil,
    show ((N - (2 * (N / 4) + 2) : ℕ) : ℤ) =
      2 * ((N / 4 : ℕ) : ℤ) + ((N % 4 : ℕ) : ℤ) - 2 by omega,
    show (((2 * (N / 4) + 2 - 4) / 2 : ℕ) : ℤ) = ((N / 4 : ℕ) : ℤ) - 1 by omega,
    show ((2 * (N / 4) + 2 : ℕ) : ℤ) = 2 * ((N / 4 : ℕ) : ℤ) + 2 by omega]; ring
/-- For `12 ≤ N`, `uDOF (aperture (miscSpacings N))` equals `miscNominalUDOF N`. -/
theorem uDOF_misc {N : ℕ} (hN : 12 ≤ N) :
    (uDOF (aperture (miscSpacings N)) : ℚ) = miscNominalUDOF N := by
  rw [uDOF_def, aperture_misc hN, miscNominalUDOF_def]
  have hdiv : 4 * (N / 4) + N % 4 = N := Nat.div_add_mod N 4
  generalize N / 4 = q at hdiv ⊢
  have hNq : (N : ℚ) = 4 * (q : ℚ) + ((N % 4 : ℕ) : ℚ) := by
    exact_mod_cast (show (N : ℤ) = 4 * (q : ℤ) + ((N % 4 : ℕ) : ℤ) by omega)
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with h | h | h | h
  · simp only [h, show N % 2 = 0 by omega, ↓reduceIte] at hNq ⊢; push_cast at hNq ⊢; rw [hNq]; ring
  · simp only [h, ↓reduceIte] at hNq ⊢; push_cast at hNq ⊢; rw [hNq]; ring
  · simp only [h, show N % 2 = 0 by omega, ↓reduceIte] at hNq ⊢; push_cast at hNq ⊢; rw [hNq]; ring
  · simp only [h, show N % 2 ≠ 0 by omega, ↓reduceIte] at hNq ⊢; push_cast at hNq ⊢; rw [hNq]; ring
/-- Explicit residue-class formulas for `uDOF (aperture (miscSpacings N))` when `12 ≤ N`. -/
theorem uDOF_misc_cases {N : ℕ} (hN : 12 ≤ N) :
    (N % 4 = 1 → (uDOF (aperture (miscSpacings N)) : ℚ) = (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 17 / 2) ∧
    (N % 2 = 0 → (uDOF (aperture (miscSpacings N)) : ℚ) = (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 9) ∧
    (N % 4 = 3 → (uDOF (aperture (miscSpacings N)) : ℚ) = (N : ℚ) ^ 2 / 2 + 3 * (N : ℚ) - 21 / 2) :=
  by rw [uDOF_misc hN, miscNominalUDOF_def]; exact ⟨fun h ↦ by simp [h],
    fun h ↦ by simp [show N % 4 ≠ 1 by omega, h],
    fun h ↦ by simp [show N % 4 ≠ 1 by omega, show N % 2 ≠ 0 by omega]⟩
/-- Weights `(1, 2 * (N / 4) - 2, 1)` at lags `1, 2, 3` of `miscSpacings N` when `12 ≤ N`. -/
theorem weight_misc {N : ℕ} (hN : 12 ≤ N) :
    weight (sensorFinset (miscSpacings N)) 1 = 1 ∧
      weight (sensorFinset (miscSpacings N)) 2 = 2 * (N / 4) - 2 ∧
      weight (sensorFinset (miscSpacings N)) 3 = 1 := by
  let P := 2 * (N / 4) + 2
  obtain ⟨w1, w2, w3⟩ := weights_split_mid (miscSpacings N) (L := [1])
    (M := [(P : ℤ) - 3] ++ List.replicate (N - P) (P : ℤ))
    (R := List.replicate ((P - 4) / 2) (2 : ℤ) ++ [3] ++ List.replicate ((P - 4) / 2) 2)
    (by dsimp only [P]; simp [miscSpacings, List.append_assoc])
    (fun _ ↦ one_le_of_mem_miscSpacings hN) (by simp)
    (fun x hx ↦ by dsimp only [P] at hx; simp at hx; omega)
  obtain ⟨hc1, hp11, hp12, hp21, ht111⟩ := countAdj_two_three_two ((P - 4) / 2)
  rw [w1, w2, w3, hc1, hp11, hp12, hp21, ht111]; dsimp only [P]; simp [List.count_replicate]; omega

end Papers.arxiv_2208_05263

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

public import Papers.arxiv_2208_05263.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Tactic

/-!
# Co-array Weight Functions and Subsegment Counting Theorems

This module formalizes the co-array weight function `\omega(d)` (Section I, line 216), Moffet's
universal lower bound `1 ≤ R` for restricted arrays (Section I, line 212), and the contiguous
subsegment counting theorems for `\omega(1), \omega(2), \omega(3)` used throughout Section III of
Shidong Zhang, Zhengchun Zhou, Guolong Cui, Xiaohu Tang, and Pingzhi Fan,
"Enhanced Low-Redundancy Restricted Array for Direction of Arrival Estimation"
(`arXiv:2208.05263v1`).

## Main declarations

- `Papers.arxiv_2208_05263.weight`: co-array weight function
  `\omega(d) = |\{(n_i, n_j) \in \mathbb{S}^2 : n_i - n_j = d\}|`.
- `Papers.arxiv_2208_05263.sum_weight_diffCoarray`: fiber identity
  `\sum_{d \in \mathcal{D}} \omega(d) = |\mathbb{S}|^2`.
- `Papers.arxiv_2208_05263.one_le_redundancyRatio_of_isHoleFree`: universal lower bound
  `1 ≤ R` for any hole-free array with `0 < L`.
- `Papers.arxiv_2208_05263.countAdjPairs` and `Papers.arxiv_2208_05263.countAdjTriples`:
  adjacent pair and triple counters on inter-sensor spacing lists.
- `Papers.arxiv_2208_05263.weight_sensorFinset_one`,
  `Papers.arxiv_2208_05263.weight_sensorFinset_two`, and
  `Papers.arxiv_2208_05263.weight_sensorFinset_three`: contiguous subsegment counting formulas
  for `\omega(1), \omega(2), \omega(3)` on any positive spacing list.

## Source correspondence

- Section I, lines 212–216 (`Shidong_paper_arxiv_v3.tex`): `weight`,
  `one_le_redundancyRatio_of_isHoleFree`.
- Section III-A, proof of Theorem 2 (`\label{mutual}`, lines 740–750):
  `weight_sensorFinset_one`, `weight_sensorFinset_two`, `weight_sensorFinset_three`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_05263

/-- The co-array weight function `\omega(d) = |\{(n_i, n_j) \in \mathbb{S}^2 : n_i - n_j = d\}|`
counting ordered sensor pairs with difference `d`. -/
def weight (S : Finset ℤ) (d : ℤ) : ℕ :=
  ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d)).card

theorem weight_def (S : Finset ℤ) (d : ℤ) :
    weight S d = ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d)).card := by rfl

/-- The weight function is even: `\omega(-d) = \omega(d)`. -/
@[simp, grind =]
theorem weight_neg (S : Finset ℤ) (d : ℤ) : weight S (-d) = weight S d := by
  simp only [weight]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, by omega⟩, rfl⟩

/-- The weight at zero lag equals the number of sensors: `\omega(0) = |\mathbb{S}|`. -/
@[simp, grind =]
theorem weight_zero (S : Finset ℤ) : weight S 0 = S.card := by
  simp only [weight, sub_eq_zero]
  have heq : (S ×ˢ S).filter (fun p ↦ p.1 = p.2) = S.image (fun x ↦ (x, x)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective]
  intro x y hxy
  exact (Prod.mk.inj hxy).1

/-- Every lag `d ∈ diffCoarray S` has positive weight `1 ≤ weight S d`. -/
theorem one_le_weight_of_mem_diffCoarray {S : Finset ℤ} {d : ℤ} (h : d ∈ diffCoarray S) :
    1 ≤ weight S d := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_diffCoarray_iff.mp h
  exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩⟩

/-- The weight `\omega(d)` vanishes whenever `d ∉ diffCoarray S`. -/
theorem weight_eq_zero_of_not_mem {S : Finset ℤ} {d : ℤ} (h : d ∉ diffCoarray S) :
    weight S d = 0 := by
  rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ huv hsub
  rw [Finset.mem_product] at huv
  exact h (mem_diffCoarray_iff.mpr ⟨u, huv.1, v, huv.2, hsub⟩)

/-- The sum of `\omega(d)` over all `d ∈ diffCoarray S` equals `|\mathbb{S}|^2`. -/
theorem sum_weight_diffCoarray (S : Finset ℤ) :
    ∑ d ∈ diffCoarray S, weight S d = S.card ^ 2 := by
  simp only [weight, sq, ← Finset.card_product]
  rw [← Finset.card_eq_sum_card_fiberwise]
  intro ⟨u, v⟩ hp
  simp only [Finset.mem_coe, Finset.mem_product, mem_diffCoarray_iff] at hp ⊢
  exact ⟨u, hp.1, v, hp.2, rfl⟩

/-- Any hole-free array `S` with positive aperture `L > 0` satisfies Moffet's universal lower bound
`1 ≤ R = N(N - 1) / (2L)`. -/
theorem one_le_redundancyRatio_of_isHoleFree {S : Finset ℤ} {L : ℤ} (h : IsHoleFree S L)
    (hL : 0 < L) : 1 ≤ redundancyRatio S.card L := by
  have hIcc : diffCoarray S = Finset.Icc (-L) L := isHoleFree_iff.mp h
  have h0_mem : (0 : ℤ) ∈ diffCoarray S := by rw [hIcc, Finset.mem_Icc]; omega
  have hsum : S.card + ((diffCoarray S).erase 0).card ≤ S.card ^ 2 := by
    rw [← sum_weight_diffCoarray S, ← Finset.add_sum_erase _ _ h0_mem, weight_zero]
    gcongr
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd ↦
      one_le_weight_of_mem_diffCoarray (Finset.mem_of_mem_erase hd)
  have herase : (((diffCoarray S).erase 0).card : ℤ) = 2 * L := by
    rw [Finset.card_erase_of_mem h0_mem]
    have hpos_card : 1 ≤ (diffCoarray S).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    rw [Nat.cast_sub hpos_card, hIcc, Int.card_Icc]; omega
  have hineq_int : 2 * L ≤ (S.card : ℤ) * ((S.card : ℤ) - 1) := by
    have hsum_int : (S.card : ℤ) + (((diffCoarray S).erase 0).card : ℤ) ≤ (S.card : ℤ) ^ 2 := by
      exact_mod_cast hsum
    linarith
  have hineq_rat : (2 * (L : ℚ)) ≤ (S.card : ℚ) * ((S.card : ℚ) - 1) := by
    exact_mod_cast hineq_int
  rw [redundancyRatio_def, le_div_iff₀ (by positivity)]
  linarith

/-- Inserting a point `a` strictly below all elements of `S` increments `weight S m` (for `0 < m`)
by `1` if `a + m ∈ S` and by `0` otherwise. -/
theorem weight_insert_of_lt {S : Finset ℤ} {a m : ℤ} (hm : 0 < m) (ha : ∀ y ∈ S, a < y) :
    weight (insert a S) m = (if a + m ∈ S then 1 else 0) + weight S m := by
  have ha_not_mem : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
  have hfilter : ((insert a S ×ˢ insert a S).filter (fun p ↦ p.1 - p.2 = m)) =
      (if a + m ∈ S then {(a + m, a)} else ∅) ∪ ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = m)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union]
    split_ifs with ham
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
        · omega
        · have := ha v hv; omega
        · left; exact ⟨by omega, rfl⟩
        · right; exact ⟨⟨hu, hv⟩, huv⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨hu, hv⟩, huv⟩)
        · exact ⟨⟨Or.inr ham, Or.inl rfl⟩, by omega⟩
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
    · simp only [Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
        · omega
        · have := ha v hv; omega
        · exfalso; apply ham; convert hu; omega
        · exact ⟨⟨hu, hv⟩, huv⟩
      · rintro ⟨⟨hu, hv⟩, huv⟩
        exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
  have hdisj : Disjoint (if a + m ∈ S then {(a + m, a)} else ∅)
      ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = m)) := by
    split_ifs with ham
    · rw [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_product]
      rintro ⟨⟨_, haS⟩, _⟩
      exact ha_not_mem haS
    · exact Finset.disjoint_empty_left _
  rw [weight, hfilter, Finset.card_union_of_disjoint hdisj, ← weight]
  split_ifs <;> simp

private theorem pairwise_lt_scanl_add {a : ℤ} {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    (List.scanl (· + ·) a D).Pairwise (· < ·) := by
  induction D generalizing a with
  | nil => simp
  | cons d rest ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    have hrest0 : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ by have := hrest x hx; omega
    simp only [List.scanl_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, ih hrest⟩
    have hle := (bounds_of_mem_scanl_add hrest0 hy).1
    omega

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `positionsOfSpacings D` is strictly
increasing. -/
theorem pairwise_lt_positionsOfSpacings {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    (positionsOfSpacings D).Pairwise (· < ·) := by
  rw [positionsOfSpacings_def]
  exact pairwise_lt_scanl_add hpos

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `positionsOfSpacings D` has no duplicate
positions. -/
theorem nodup_positionsOfSpacings {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    (positionsOfSpacings D).Nodup :=
  (pairwise_lt_positionsOfSpacings hpos).imp ne_of_lt

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `(sensorFinset D).card = D.length + 1`. -/
theorem card_sensorFinset_of_one_le {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    (sensorFinset D).card = D.length + 1 := by
  rw [sensorFinset_def, List.toFinset_card_of_nodup (nodup_positionsOfSpacings hpos),
    length_positionsOfSpacings]

/-- Counts occurrences of the adjacent pair `(a, b)` in a spacing list `D : List ℤ`. -/
def countAdjPairs (a b : ℤ) : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = a ∧ y = b then 1 else 0) + countAdjPairs a b (y :: rest)

@[simp, grind =]
theorem countAdjPairs_nil (a b : ℤ) : countAdjPairs a b [] = 0 := by rfl

@[simp, grind =]
theorem countAdjPairs_singleton (a b x : ℤ) : countAdjPairs a b [x] = 0 := by rfl

@[simp, grind =]
theorem countAdjPairs_cons_cons (a b x y : ℤ) (rest : List ℤ) :
    countAdjPairs a b (x :: y :: rest) =
      (if x = a ∧ y = b then 1 else 0) + countAdjPairs a b (y :: rest) := by rfl

/-- Evaluates `countAdjPairs` on `x :: (List.replicate m d ++ rest)` when `1 ≤ m`. -/
theorem countAdjPairs_cons_replicate_append (a b x d : ℤ) {m : ℕ} (hm : 1 ≤ m) (rest : List ℤ) :
    countAdjPairs a b (x :: (List.replicate m d ++ rest)) =
      (if x = a ∧ d = b then 1 else 0) + countAdjPairs a b (List.replicate m d ++ rest) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [List.replicate_succ]

/-- Evaluates `countAdjPairs` on `x :: List.replicate m d` when `1 ≤ m`. -/
theorem countAdjPairs_cons_replicate (a b x d : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    countAdjPairs a b (x :: List.replicate m d) =
      (if x = a ∧ d = b then 1 else 0) + countAdjPairs a b (List.replicate m d) := by
  simpa using countAdjPairs_cons_replicate_append a b x d hm []

/-- Evaluates `countAdjPairs` across a leading `List.replicate m d` block when `1 ≤ m`. -/
theorem countAdjPairs_replicate_append (a b d : ℤ) {m : ℕ} (hm : 1 ≤ m) (rest : List ℤ) :
    countAdjPairs a b (List.replicate m d ++ rest) =
      (if d = a ∧ d = b then m - 1 else 0) + countAdjPairs a b (d :: rest) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : List.replicate (k + 1 + 1) d ++ rest =
        d :: d :: (List.replicate k d ++ rest) := by simp [List.replicate_succ]
    have h2 : List.replicate (k + 1) d ++ rest =
        d :: (List.replicate k d ++ rest) := by simp [List.replicate_succ]
    rw [h1, countAdjPairs_cons_cons, ← h2, ih (Nat.le_add_left 1 k)]
    split_ifs <;> omega

@[simp, grind =]
theorem countAdjPairs_replicate (a b d : ℤ) (m : ℕ) :
    countAdjPairs a b (List.replicate m d) = if d = a ∧ d = b then m - 1 else 0 := by
  cases m with
  | zero => simp
  | succ k => simpa using countAdjPairs_replicate_append a b d (Nat.le_add_left 1 k) []

/-- Counts occurrences of the adjacent triple `(a, b, c)` in a spacing list `D : List ℤ`. -/
def countAdjTriples (a b c : ℤ) : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | [_, _] => 0
  | x :: y :: z :: rest =>
    (if x = a ∧ y = b ∧ z = c then 1 else 0) + countAdjTriples a b c (y :: z :: rest)

@[simp, grind =]
theorem countAdjTriples_nil (a b c : ℤ) : countAdjTriples a b c [] = 0 := by rfl

@[simp, grind =]
theorem countAdjTriples_singleton (a b c x : ℤ) : countAdjTriples a b c [x] = 0 := by rfl

@[simp, grind =]
theorem countAdjTriples_pair (a b c x y : ℤ) : countAdjTriples a b c [x, y] = 0 := by rfl

@[simp, grind =]
theorem countAdjTriples_cons_cons_cons (a b c x y z : ℤ) (rest : List ℤ) :
    countAdjTriples a b c (x :: y :: z :: rest) =
      (if x = a ∧ y = b ∧ z = c then 1 else 0) + countAdjTriples a b c (y :: z :: rest) := by rfl

/-- Evaluates `countAdjTriples` on `x :: y :: (List.replicate m d ++ rest)` when `1 ≤ m`. -/
theorem countAdjTriples_cons_cons_replicate_append (a b c x y d : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (rest : List ℤ) :
    countAdjTriples a b c (x :: y :: (List.replicate m d ++ rest)) =
      (if x = a ∧ y = b ∧ d = c then 1 else 0) +
        countAdjTriples a b c (y :: (List.replicate m d ++ rest)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [List.replicate_succ]

/-- Evaluates `countAdjTriples` on `x :: y :: List.replicate m d` when `1 ≤ m`. -/
theorem countAdjTriples_cons_cons_replicate (a b c x y d : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    countAdjTriples a b c (x :: y :: List.replicate m d) =
      (if x = a ∧ y = b ∧ d = c then 1 else 0) +
        countAdjTriples a b c (y :: List.replicate m d) := by
  simpa using countAdjTriples_cons_cons_replicate_append a b c x y d hm []

/-- Evaluates `countAdjTriples` on `x :: (List.replicate m d ++ rest)` when `2 ≤ m`. -/
theorem countAdjTriples_cons_replicate_append (a b c x d : ℤ) {m : ℕ} (hm : 2 ≤ m)
    (rest : List ℤ) :
    countAdjTriples a b c (x :: (List.replicate m d ++ rest)) =
      (if x = a ∧ d = b ∧ d = c then 1 else 0) +
        countAdjTriples a b c (List.replicate m d ++ rest) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [List.replicate_succ]

/-- Evaluates `countAdjTriples` on `x :: List.replicate m d` when `2 ≤ m`. -/
theorem countAdjTriples_cons_replicate (a b c x d : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    countAdjTriples a b c (x :: List.replicate m d) =
      (if x = a ∧ d = b ∧ d = c then 1 else 0) +
        countAdjTriples a b c (List.replicate m d) := by
  simpa using countAdjTriples_cons_replicate_append a b c x d hm []

/-- Evaluates `countAdjTriples` across a leading `List.replicate m d` block when `2 ≤ m`. -/
theorem countAdjTriples_replicate_append (a b c d : ℤ) {m : ℕ} (hm : 2 ≤ m) (rest : List ℤ) :
    countAdjTriples a b c (List.replicate m d ++ rest) =
      (if d = a ∧ d = b ∧ d = c then m - 2 else 0) + countAdjTriples a b c (d :: d :: rest) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : List.replicate (k + 1 + 2) d ++ rest =
        d :: d :: d :: (List.replicate k d ++ rest) := by simp [List.replicate_succ]
    have h2 : List.replicate (k + 2) d ++ rest =
        d :: d :: (List.replicate k d ++ rest) := by simp [List.replicate_succ]
    rw [h1, countAdjTriples_cons_cons_cons, ← h2, ih (Nat.le_add_left 2 k)]
    split_ifs <;> omega

@[simp, grind =]
theorem countAdjTriples_replicate (a b c d : ℤ) (m : ℕ) :
    countAdjTriples a b c (List.replicate m d) = if d = a ∧ d = b ∧ d = c then m - 2 else 0 := by
  rcases m with _ | _ | k
  · simp
  · simp
  · simpa using countAdjTriples_replicate_append a b c d (Nat.le_add_left 2 k) []

private theorem mem_scanl_add_one_iff (a d : ℤ) {rest : List ℤ} (hd : 1 ≤ d)
    (hrest : ∀ x ∈ rest, 1 ≤ x) :
    a + 1 ∈ (List.scanl (· + ·) (a + d) rest).toFinset ↔ d = 1 := by
  have hrest0 : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ by have := hrest x hx; omega
  rw [List.mem_toFinset]
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hle := (bounds_of_mem_scanl_add hrest0 hmem).1; omega
  · rintro rfl; exact start_mem_scanl_add (a + 1) rest

private theorem weight_scanl_cons (a d : ℤ) {m : ℤ} (hm : 0 < m) {rest : List ℤ}
    (hpos : ∀ x ∈ d :: rest, 1 ≤ x) :
    weight (List.scanl (· + ·) a (d :: rest)).toFinset m =
      (if a + m ∈ (List.scanl (· + ·) (a + d) rest).toFinset then 1 else 0) +
        weight (List.scanl (· + ·) (a + d) rest).toFinset m := by
  have hd : 1 ≤ d := hpos d List.mem_cons_self
  have hrest0 : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ by
    have := hpos x (List.mem_cons_of_mem d hx); omega
  rw [scanl_add_cons_toFinset, weight_insert_of_lt hm]
  intro y hy
  have hle := (bounds_of_mem_scanl_add hrest0 (List.mem_toFinset.mp hy)).1
  omega

private theorem weight_scanl_one (a : ℤ) {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (List.scanl (· + ·) a D).toFinset 1 = D.count 1 := by
  induction D generalizing a with
  | nil => simp [weight]
  | cons d rest ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    rw [weight_scanl_cons a d (by omega) hpos, ih (a + d) hrest]
    simp only [List.count_cons, beq_iff_eq, mem_scanl_add_one_iff a d hd hrest]
    omega

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `\omega(1)` equals `D.count 1`. -/
theorem weight_sensorFinset_one {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (sensorFinset D) 1 = D.count 1 := by
  rw [sensorFinset_def, positionsOfSpacings_def]
  exact weight_scanl_one 0 hpos

private theorem weight_scanl_two (a : ℤ) {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (List.scanl (· + ·) a D).toFinset 2 = D.count 2 + countAdjPairs 1 1 D := by
  induction D generalizing a with
  | nil => simp [weight]
  | cons d rest ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    rw [weight_scanl_cons a d (by omega) hpos, ih (a + d) hrest]
    simp only [List.count_cons, beq_iff_eq]
    cases rest with
    | nil =>
      simp only [List.scanl_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton, countAdjPairs_singleton]
      by_cases hd2 : d = 2 <;> simp [hd2]; omega
    | cons d₂ rest' =>
      have hd₂ : 1 ≤ d₂ := hrest d₂ List.mem_cons_self
      have hrest'0 : ∀ x ∈ rest', 0 ≤ x := fun x hx ↦ by
        have := hrest x (List.mem_cons_of_mem d₂ hx); omega
      have hmem_iff : a + 2 ∈ (List.scanl (· + ·) (a + d) (d₂ :: rest')).toFinset ↔
          d = 2 ∨ (d = 1 ∧ d₂ = 1) := by
        simp only [List.scanl_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro (hEq | hmem)
          · left; omega
          · have hle := (bounds_of_mem_scanl_add hrest'0 hmem).1
            right; omega
        · rintro (rfl | ⟨rfl, rfl⟩)
          · left; rfl
          · right; convert start_mem_scanl_add (a + 1 + 1) rest' using 1; ring
      simp only [countAdjPairs_cons_cons, hmem_iff]
      by_cases hd2 : d = 2
      · simp [hd2]; omega
      · by_cases h11 : d = 1 ∧ d₂ = 1 <;> simp [hd2, h11]; omega

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `\omega(2)` equals `D.count 2 +
countAdjPairs 1 1 D`. -/
theorem weight_sensorFinset_two {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (sensorFinset D) 2 = D.count 2 + countAdjPairs 1 1 D := by
  rw [sensorFinset_def, positionsOfSpacings_def]
  exact weight_scanl_two 0 hpos

private theorem weight_scanl_three (a : ℤ) {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (List.scanl (· + ·) a D).toFinset 3 =
      D.count 3 + countAdjPairs 1 2 D + countAdjPairs 2 1 D + countAdjTriples 1 1 1 D := by
  induction D generalizing a with
  | nil => simp [weight]
  | cons d rest ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
    rw [weight_scanl_cons a d (by omega) hpos, ih (a + d) hrest]
    simp only [List.count_cons, beq_iff_eq]
    rcases rest with _ | ⟨d₂, _ | ⟨d₃, rest''⟩⟩
    · simp only [List.scanl_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton, countAdjPairs_singleton, countAdjTriples_singleton]
      by_cases hd3 : d = 3 <;> simp [hd3]; omega
    · have hd₂ : 1 ≤ d₂ := hrest d₂ List.mem_cons_self
      have hmem_iff : a + 3 ∈ (List.scanl (· + ·) (a + d) [d₂]).toFinset ↔
          d = 3 ∨ (d = 1 ∧ d₂ = 2) ∨ (d = 2 ∧ d₂ = 1) := by
        simp only [List.scanl_cons, List.scanl_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_insert, Finset.mem_singleton]
        omega
      simp only [countAdjPairs_cons_cons, countAdjPairs_singleton, countAdjTriples_pair, hmem_iff]
      by_cases hd3 : d = 3
      · simp [hd3]; omega
      · by_cases h12 : d = 1 ∧ d₂ = 2
        · simp [h12]
        · by_cases h21 : d = 2 ∧ d₂ = 1 <;> simp [hd3, h12, h21]
    · have hd₂ : 1 ≤ d₂ := hrest d₂ List.mem_cons_self
      have hd₃ : 1 ≤ d₃ := hrest d₃ (List.mem_cons_of_mem d₂ List.mem_cons_self)
      have hrest''0 : ∀ x ∈ rest'', 0 ≤ x := fun x hx ↦ by
        have := hrest x (List.mem_cons_of_mem d₂ (List.mem_cons_of_mem d₃ hx)); omega
      have hmem_iff : a + 3 ∈ (List.scanl (· + ·) (a + d) (d₂ :: d₃ :: rest'')).toFinset ↔
          d = 3 ∨ (d = 1 ∧ d₂ = 2) ∨ (d = 2 ∧ d₂ = 1) ∨ (d = 1 ∧ d₂ = 1 ∧ d₃ = 1) := by
        simp only [List.scanl_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro (hEq1 | hEq2 | hmem)
          · omega
          · omega
          · have hle := (bounds_of_mem_scanl_add hrest''0 hmem).1; omega
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · left; rfl
          · right; left; ring
          · right; left; ring
          · right; right; convert start_mem_scanl_add (a + 1 + 1 + 1) rest'' using 1; ring
      simp only [countAdjPairs_cons_cons, countAdjTriples_cons_cons_cons, hmem_iff]
      by_cases hd3 : d = 3
      · simp [hd3]; omega
      · by_cases h12 : d = 1 ∧ d₂ = 2
        · simp [h12]; omega
        · by_cases h21 : d = 2 ∧ d₂ = 1
          · simp [h21]; omega
          · by_cases h111 : d = 1 ∧ d₂ = 1 ∧ d₃ = 1 <;> simp [hd3, h12, h21, h111]; omega

/-- For any positive spacing list (`∀ x ∈ D, 1 ≤ x`), `\omega(3)` equals `D.count 3 +
countAdjPairs 1 2 D + countAdjPairs 2 1 D + countAdjTriples 1 1 1 D`. -/
theorem weight_sensorFinset_three {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    weight (sensorFinset D) 3 =
      D.count 3 + countAdjPairs 1 2 D + countAdjPairs 2 1 D + countAdjTriples 1 1 1 D := by
  rw [sensorFinset_def, positionsOfSpacings_def]
  exact weight_scanl_three 0 hpos

end Papers.arxiv_2208_05263

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.OneMachineDecActive
public import Papers.arxiv_2203_14310.SeqAVL
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Euler-Tour Combinatorics of the 1-Machine Greedy Tree (§2.2 & §2.4)

For any monotonic active collection `A : Finset (Interval α)` (satisfying `activeSet A = A`),
the 1-machine greedy forest has parent relation `LC(A, c) = some P` and roots `LC(A, c) = none`,
with children of every node ordered by `<` (`≺`).

This module defines the canonical preorder Euler tour `greedyFullTour A : List (EttToken α)`
with weights `ettDelta (.enter _) = 1`, `ettDelta (.exit _) = -1`, and proves:
1. Balanced-parenthesis & prefix-sum invariants (`sum = 0`, `minPref = 0`, strictly positive inside
   every node's tour, prefix sum before `.enter I` equals `greedyDepth A I - 1`).
2. Unique occurrence & exact subtree-containment equivalence: `J ∈ greedyChain A I` iff
   `pre(J) ≤ pre(I) ∧ pre(I) ≤ post(J)`.
3. Same-layer preorder monotonicity: if `greedyDepth A I₁ = greedyDepth A I₂` and `I₁ < I₂`, then
   `post(I₁) < pre(I₂)` (used in §2.4 for 2D indirect switching rectangles `[d, ∞) × [pre, post]`).
4. Exact level-ancestor characterization via rightmost prefix sum `≤ d' - 1`.
5. Exact list-splice equations for atomic deletion (`greedyFullTour_erase`) and atomic insertion
   (`greedyFullTour_insert`) of an active interval, powering `GreedyTreeETT.lean`.
-/

public section

namespace Papers.arxiv_2203_14310

section EulerTour

/-- Tokens in the preorder Euler tour of a 1-machine greedy tree. -/
inductive EttToken (α : Type) [LinearOrder α] where
  /-- Entry into node `I` (weight `+1`). -/
  | enter (I : Interval α)
  /-- Exit from node `I` (weight `-1`). -/
  | exit (I : Interval α)
  deriving DecidableEq

variable {α : Type} [LinearOrder α]

/-- Signed depth weight of an Euler-tour token (`+1` on enter, `-1` on exit). -/
@[expose] def ettDelta : EttToken α → ℤ
  | .enter _ => 1
  | .exit _ => -1

/-- Depth weight of an entry token is `1`. -/
theorem ettDelta_enter (I : Interval α) : ettDelta (.enter I) = 1 := rfl

/-- Depth weight of an exit token is `-1`. -/
theorem ettDelta_exit (I : Interval α) : ettDelta (.exit I) = -1 := rfl

/-- Children of `I` in the greedy tree of `A`, sorted strictly by `<` (`≺`). -/
@[expose] def greedyChildren (A : Finset (Interval α)) (I : Interval α) : List (Interval α) :=
  (A.filter (fun c => leftmostCompatible A c = some I)).sort (· ≤ ·)

/-- Roots of the greedy tree of `A` (children of artificial root `⊥`), sorted strictly by `<`. -/
@[expose] def greedyRoots (A : Finset (Interval α)) : List (Interval α) :=
  (A.filter (fun c => leftmostCompatible A c = none)).sort (· ≤ ·)

/-- The empty collection has no greedy roots. -/
theorem greedyRoots_empty : greedyRoots (∅ : Finset (Interval α)) = [] := by
  simp [greedyRoots]

theorem mem_greedyChildren_iff {A : Finset (Interval α)} {I c : Interval α} :
    c ∈ greedyChildren A I ↔ c ∈ A ∧ leftmostCompatible A c = some I := by
  simp [greedyChildren]

theorem mem_greedyRoots_iff {A : Finset (Interval α)} {c : Interval α} :
    c ∈ greedyRoots A ↔ c ∈ A ∧ leftmostCompatible A c = none := by
  simp [greedyRoots]

theorem greedyChildren_pairwise_lt (A : Finset (Interval α)) (I : Interval α) :
    (greedyChildren A I).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort
    (A.filter (fun c => leftmostCompatible A c = some I)) (· ≤ ·)
  have hnd := Finset.sort_nodup
    (A.filter (fun c => leftmostCompatible A c = some I)) (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (greedyChildren A I)[i] ≠ (greedyChildren A I)[j] := fun heq =>
    absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

theorem greedyRoots_pairwise_lt (A : Finset (Interval α)) :
    (greedyRoots A).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort
    (A.filter (fun c => leftmostCompatible A c = none)) (· ≤ ·)
  have hnd := Finset.sort_nodup
    (A.filter (fun c => leftmostCompatible A c = none)) (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (greedyRoots A)[i] ≠ (greedyRoots A)[j] := fun heq =>
    absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

/-- Helper: strict measure decrease from parent `I` to any greedy child `c ∈ greedyChildren A I`. -/
theorem child_measure_lt {A : Finset (Interval α)} {I c : Interval α}
    (hc : c ∈ greedyChildren A I) :
    (A.filter (fun K => K.finish < c.finish)).card <
      (A.filter (fun K => K.finish < I.finish)).card := by
  obtain ⟨hcA, hlc⟩ := mem_greedyChildren_iff.mp hc
  have hlt : c.finish < I.finish := leftmostCompatible_finish_lt hlc
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro K hK
    rw [Finset.mem_filter] at hK ⊢
    exact ⟨hK.1, lt_trans hK.2 hlt⟩
  · exact ⟨c, Finset.mem_filter.mpr ⟨hcA, hlt⟩, by simp⟩

/-- Preorder Euler tour of the subtree rooted at `I` in the greedy tree of `A`. -/
def greedySubtreeTour (A : Finset (Interval α)) (I : Interval α) : List (EttToken α) :=
  .enter I ::
    ((greedyChildren A I).attach.flatMap (fun ⟨c, hc⟩ =>
      have : (A.filter (fun K => K.finish < c.finish)).card <
          (A.filter (fun K => K.finish < I.finish)).card := child_measure_lt hc
      greedySubtreeTour A c)) ++ [.exit I]
termination_by (A.filter (fun K => K.finish < I.finish)).card

private theorem flatMap_attach_eq {β γ : Type} (l : List β) (f : β → List γ) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    congr 1

/-- Clean unfolding equation for `greedySubtreeTour`. -/
theorem greedySubtreeTour_eq (A : Finset (Interval α)) (I : Interval α) :
    greedySubtreeTour A I =
      .enter I :: (greedyChildren A I).flatMap (greedySubtreeTour A) ++ [.exit I] := by
  rw [greedySubtreeTour.eq_def]
  simp only [flatMap_attach_eq]

/-- Full preorder Euler tour of the greedy tree of `A`. -/
@[expose] def greedyFullTour (A : Finset (Interval α)) : List (EttToken α) :=
  (greedyRoots A).flatMap (greedySubtreeTour A)

/-- Express `greedyFullTour A` as the concatenation of root subtree tours. -/
theorem greedyFullTour_eq_flatMap (A : Finset (Interval α)) :
    greedyFullTour A = (greedyRoots A).flatMap (greedySubtreeTour A) := rfl

/-- The full Euler tour of `∅` is empty. -/
theorem greedyFullTour_empty : greedyFullTour (∅ : Finset (Interval α)) = [] := by
  simp [greedyFullTour, greedyRoots]

/-! ### Helper Lemmas on Sorted Lists and Prefix Sums -/

theorem list_eq_of_pairwise_lt_mem_iff {β : Type} [LinearOrder β] {l₁ l₂ : List β}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a tl₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b tl₂ =>
      obtain ⟨ha_lt, htl₁⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb_lt, htl₂⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha2 : a = b ∨ a ∈ tl₂ := List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..))
        have hb1 : b = a ∨ b ∈ tl₁ := List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..))
        rcases ha2 with rfl | ha_in
        · rfl
        · rcases hb1 with rfl | hb_in
          · rfl
          · exact absurd (lt_trans (ha_lt b hb_in) (hb_lt a ha_in)) (lt_irrefl a)
      subst hab
      congr 1
      apply ih htl₁ htl₂
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx)) with rfl | h
        · exact absurd (ha_lt x hx) (lt_irrefl x)
        · exact h
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx)) with rfl | h
        · exact absurd (hb_lt x hx) (lt_irrefl x)
        · exact h

/-- Total `ettDelta` sum of `greedySubtreeTour A I` is `0`, and every proper nonempty prefix has
strictly positive sum (`≥ 1`). -/
theorem greedySubtreeTour_balanced (A : Finset (Interval α)) (I : Interval α) :
    ((greedySubtreeTour A I).map ettDelta).sum = 0 ∧
    (∀ k, 1 ≤ k → k < (greedySubtreeTour A I).length →
      1 ≤ (((greedySubtreeTour A I).take k).map ettDelta).sum) ∧
    (∀ k, 0 ≤ (((greedySubtreeTour A I).take k).map ettDelta).sum) := by
  induction hn : (A.filter (fun K => K.finish < I.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    have hch : ∀ c ∈ greedyChildren A I,
        ((greedySubtreeTour A c).map ettDelta).sum = 0 ∧
        (∀ k, 0 ≤ (((greedySubtreeTour A c).take k).map ettDelta).sum) := by
      intro c hc
      have h := ih _ (hn ▸ child_measure_lt hc) c rfl
      exact ⟨h.1, h.2.2⟩
    have hflat : ∀ (l : List (Interval α)),
        (∀ c ∈ l, ((greedySubtreeTour A c).map ettDelta).sum = 0 ∧
          (∀ k, 0 ≤ (((greedySubtreeTour A c).take k).map ettDelta).sum)) →
        ((l.flatMap (greedySubtreeTour A)).map ettDelta).sum = 0 ∧
        (∀ k, 0 ≤ (((l.flatMap (greedySubtreeTour A)).take k).map ettDelta).sum) := by
      intro l hl
      induction l with
      | nil => simp
      | cons c tl iht =>
        obtain ⟨hc0, hcpos⟩ := hl c (List.mem_cons_self ..)
        obtain ⟨htl0, htlpos⟩ := iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.map_append, List.sum_append, hc0, htl0, add_zero,
          true_and]
        intro k
        rw [List.take_append, List.map_append, List.sum_append]
        by_cases hkl : k ≤ (greedySubtreeTour A c).length
        · have hsub : k - (greedySubtreeTour A c).length = 0 := by omega
          rw [hsub, List.take_zero, List.map_nil, List.sum_nil, add_zero]
          exact hcpos k
        · rw [List.take_of_length_le (by omega), hc0, zero_add]
          exact htlpos _
    obtain ⟨hf0, hfpos⟩ := hflat (greedyChildren A I) hch
    rw [greedySubtreeTour_eq]
    have hsum : ((EttToken.enter I :: (greedyChildren A I).flatMap (greedySubtreeTour A) ++
        [EttToken.exit I]).map ettDelta).sum = 0 := by
      simp [ettDelta, hf0]
    have hstrict : ∀ k, 1 ≤ k →
        k < (EttToken.enter I :: (greedyChildren A I).flatMap (greedySubtreeTour A) ++
          [EttToken.exit I]).length →
        1 ≤ (((EttToken.enter I :: (greedyChildren A I).flatMap (greedySubtreeTour A) ++
          [EttToken.exit I]).take k).map ettDelta).sum := by
      intro k hk1 hklt
      cases k with
      | zero => omega
      | succ k' =>
        rw [List.cons_append, List.length_cons, List.length_append,
          List.length_singleton] at hklt
        rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by omega),
          List.map_cons, List.sum_cons]
        have := hfpos k'
        simp only [ettDelta]
        omega
    refine ⟨hsum, hstrict, fun k => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hklt : k < (EttToken.enter I ::
          (greedyChildren A I).flatMap (greedySubtreeTour A) ++ [EttToken.exit I]).length
      · have := hstrict k (by omega) hklt; omega
      · rw [List.take_of_length_le (by omega), hsum]

theorem greedyFullTour_sum_zero (A : Finset (Interval α)) :
    ((greedyFullTour A).map ettDelta).sum = 0 := by
  unfold greedyFullTour
  induction greedyRoots A with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      (greedySubtreeTour_balanced A r).1, ih, add_zero]

theorem greedyFullTour_nonneg_prefix (A : Finset (Interval α)) (k : ℕ) :
    0 ≤ (((greedyFullTour A).take k).map ettDelta).sum := by
  unfold greedyFullTour
  induction greedyRoots A generalizing k with
  | nil => simp
  | cons r tl ih =>
    rw [List.flatMap_cons, List.take_append, List.map_append, List.sum_append]
    by_cases hk : k ≤ (greedySubtreeTour A r).length
    · have hsub : k - (greedySubtreeTour A r).length = 0 := by omega
      rw [hsub, List.take_zero, List.map_nil, List.sum_nil, add_zero]
      exact (greedySubtreeTour_balanced A r).2.2 k
    · rw [List.take_of_length_le (by omega), (greedySubtreeTour_balanced A r).1, zero_add]
      exact ih _

/-! ### Membership, Disjointness, and Exact Subtree Positions -/

/-- Exact token membership in `greedySubtreeTour A R`: tokens belong to nodes `I` whose greedy
chain contains `R`. -/
theorem mem_greedySubtreeTour_iff {A : Finset (Interval α)} {R : Interval α}
    (hRA : R ∈ A) (t : EttToken α) :
    t ∈ greedySubtreeTour A R ↔
      ∃ I ∈ A, (t = .enter I ∨ t = .exit I) ∧ R ∈ greedyChain A I := by
  induction hn : (A.filter (fun K => K.finish < R.finish)).card using Nat.strongRecOn
    generalizing R with
  | ind n ih =>
    rw [greedySubtreeTour_eq]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_nil_iff, or_false]
    constructor
    · rintro (rfl | ⟨c, hc, htc⟩ | rfl)
      · exact ⟨R, hRA, Or.inl rfl, List.mem_of_head? (greedyChain_head? A R)⟩
      · obtain ⟨hcA, hlc_c⟩ := mem_greedyChildren_iff.mp hc
        obtain ⟨I, hIA, htok, hmem_c⟩ :=
          (ih _ (hn ▸ child_measure_lt hc) hcA rfl).mp htc
        refine ⟨I, hIA, htok, ?_⟩
        -- `c ∈ greedyChain A I` and `LC(A, c) = some R` implies `R ∈ greedyChain A I`!
        have htrans : ∀ (J : Interval α), c ∈ greedyChain A J → R ∈ greedyChain A J := by
          intro J hJ
          induction hm : (A.filter (fun K => J.finish < K.finish)).card using Nat.strongRecOn
            generalizing J with
          | ind m ihm =>
            cases hlcJ : leftmostCompatible A J with
            | none =>
              rw [greedyChain_of_none hlcJ, List.mem_singleton] at hJ
              subst hJ
              rw [hlcJ] at hlc_c; cases hlc_c
            | some J' =>
              rw [greedyChain_of_some hlcJ, List.mem_cons] at hJ ⊢
              rcases hJ with rfl | hJ'
              · right
                rw [hlcJ] at hlc_c; cases hlc_c
                exact List.mem_of_head? (greedyChain_head? A R)
              · right
                have hlt : (A.filter (fun K => J'.finish < K.finish)).card < m := by
                  rw [← hm]
                  have hf := leftmostCompatible_finish_lt hlcJ
                  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
                  · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hf hK.2⟩
                  · exact ⟨J', Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlcJ, hf⟩, by simp⟩
                exact ihm _ hlt J' hJ' rfl
        exact htrans I hmem_c
      · exact ⟨R, hRA, Or.inr rfl, List.mem_of_head? (greedyChain_head? A R)⟩
    · rintro ⟨I, hIA, htok, hRmem⟩
      by_cases hIR : I = R
      · subst hIR
        rcases htok with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · -- Since `I ≠ R` and `R ∈ greedyChain A I`, `greedyChain A I` passes through a child of `R`!
        have hex_child : ∃ c ∈ greedyChildren A R, c ∈ greedyChain A I := by
          clear ih hn htok
          induction hm : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
            generalizing I with
          | ind m ihm =>
            cases hlcI : leftmostCompatible A I with
            | none =>
              rw [greedyChain_of_none hlcI, List.mem_singleton] at hRmem
              exact absurd hRmem.symm hIR
            | some J =>
              rw [greedyChain_of_some hlcI, List.mem_cons] at hRmem
              rcases hRmem with rfl | hR_in_J
              · exact absurd rfl hIR
              · by_cases hJR : J = R
                · subst hJR
                  exact ⟨I, mem_greedyChildren_iff.mpr ⟨hIA, hlcI⟩,
                    List.mem_of_head? (greedyChain_head? A I)⟩
                · have hlt : (A.filter (fun K => J.finish < K.finish)).card < m := by
                    rw [← hm]
                    have hf := leftmostCompatible_finish_lt hlcI
                    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
                    · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hf hK.2⟩
                    · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlcI, hf⟩, by simp⟩
                  obtain ⟨c, hc, hcm⟩ :=
                    ihm _ hlt J (leftmostCompatible_mem hlcI) hR_in_J hJR rfl
                  exact ⟨c, hc, by rw [greedyChain_of_some hlcI]; exact List.mem_cons_of_mem _ hcm⟩
        obtain ⟨c, hc, hcm⟩ := hex_child
        right; left
        exact ⟨c, hc, (ih _ (hn ▸ child_measure_lt hc)
          (mem_greedyChildren_iff.mp hc).1 rfl).mpr ⟨I, hIA, htok, hcm⟩⟩

/-- Every `I ∈ A` reaches a unique root in `greedyRoots A` via `greedyChain A I`. -/
theorem exists_root_in_greedyChain {A : Finset (Interval α)} {I : Interval α} (hIA : I ∈ A) :
    ∃ R ∈ greedyRoots A, R ∈ greedyChain A I := by
  induction hm : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind m ihm =>
    cases hlc : leftmostCompatible A I with
    | none =>
      exact ⟨I, mem_greedyRoots_iff.mpr ⟨hIA, hlc⟩, List.mem_of_head? (greedyChain_head? A I)⟩
    | some J =>
      have hlt : (A.filter (fun K => J.finish < K.finish)).card < m := by
        rw [← hm]
        have hf := leftmostCompatible_finish_lt hlc
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hf hK.2⟩
        · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlc, hf⟩, by simp⟩
      obtain ⟨R, hR, hRm⟩ := ihm _ hlt (leftmostCompatible_mem hlc) rfl
      exact ⟨R, hR, by rw [greedyChain_of_some hlc]; exact List.mem_cons_of_mem _ hRm⟩

/-- Exact token membership in `greedyFullTour A`. -/
theorem mem_greedyFullTour_iff {A : Finset (Interval α)} (t : EttToken α) :
    t ∈ greedyFullTour A ↔ ∃ I ∈ A, t = .enter I ∨ t = .exit I := by
  unfold greedyFullTour
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨R, hR, ht⟩
    obtain ⟨I, hIA, htok, _⟩ := (mem_greedySubtreeTour_iff (mem_greedyRoots_iff.mp hR).1 t).mp ht
    exact ⟨I, hIA, htok⟩
  · rintro ⟨I, hIA, htok⟩
    obtain ⟨R, hR, hRm⟩ := exists_root_in_greedyChain hIA
    exact ⟨R, hR, (mem_greedySubtreeTour_iff (mem_greedyRoots_iff.mp hR).1 t).mpr
      ⟨I, hIA, htok, hRm⟩⟩

/-- Helper: every element of `greedyChain A I` other than `I` has finish time strictly greater
than `I.finish`. -/
theorem greedyChain_tail_finish_gt {A : Finset (Interval α)} {I J : Interval α}
    (hmem : J ∈ (greedyChain A I).tail) : I.finish < J.finish := by
  induction hm : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind m ihm =>
    cases hlc : leftmostCompatible A I with
    | none => rw [greedyChain_of_none hlc] at hmem; simp at hmem
    | some K =>
      rw [greedyChain_of_some hlc, List.tail_cons] at hmem
      have hf := leftmostCompatible_finish_lt hlc
      cases hK : greedyChain A K with
      | nil => have := greedyChain_head? A K; rw [hK] at this; cases this
      | cons hd tl =>
        have hhd : hd = K :=
          Option.some.inj (by have h0 := greedyChain_head? A K; rw [hK] at h0; exact h0)
        subst hd
        rw [hK, List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact hf
        · have hlt : (A.filter (fun M => K.finish < M.finish)).card < m := by
            rw [← hm]
            refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
            · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
            · exact ⟨K, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlc, hf⟩, by simp⟩
          exact lt_trans hf (ihm _ hlt (by rw [hK]; exact htl) rfl)

/-- Helper: if `J ∈ greedyChain A I` and `J ≠ I`, then `I.finish < J.finish`. -/
theorem greedyChain_finish_lt_of_ne {A : Finset (Interval α)} {I J : Interval α}
    (hmem : J ∈ greedyChain A I) (hne : J ≠ I) : I.finish < J.finish := by
  cases h : greedyChain A I with
  | nil => rw [h] at hmem; simp at hmem
  | cons hd tl =>
    have hhd : hd = I :=
      Option.some.inj (by have h0 := greedyChain_head? A I; rw [h] at h0; exact h0)
    subst hd
    rw [h, List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact absurd rfl hne
    · exact greedyChain_tail_finish_gt (by rw [h]; exact htl)

/-- Two distinct nodes with the same parent (or both roots) have disjoint `greedySubtreeTour`s. -/
theorem greedySubtreeTour_disjoint_of_same_parent {A : Finset (Interval α)} {R₁ R₂ : Interval α}
    (hR₁ : R₁ ∈ A) (hR₂ : R₂ ∈ A) (hne : R₁ ≠ R₂)
    (hp : leftmostCompatible A R₁ = leftmostCompatible A R₂) :
    ∀ t, t ∈ greedySubtreeTour A R₁ → t ∉ greedySubtreeTour A R₂ := by
  intro t ht1 ht2
  obtain ⟨I, hIA, htok1, h1⟩ := (mem_greedySubtreeTour_iff hR₁ t).mp ht1
  obtain ⟨I', _, htok2, h2⟩ := (mem_greedySubtreeTour_iff hR₂ t).mp ht2
  have hII : I = I' := by
    rcases htok1 with rfl | rfl <;> rcases htok2 with h | h <;> cases h <;> rfl
  subst hII
  -- Both `R₁` and `R₂` lie on `greedyChain A I`, so one is an ancestor of the other.
  have hchain_sub : ∀ (X Y Z : Interval α),
      Y ∈ greedyChain A X → Z ∈ greedyChain A X → Y.finish < Z.finish →
      Z ∈ greedyChain A Y := by
    intro X Y Z hY hZ hlt
    induction hm : (A.filter (fun K => X.finish < K.finish)).card using Nat.strongRecOn
      generalizing X with
    | ind m ihm =>
      cases hlcX : leftmostCompatible A X with
      | none =>
        rw [greedyChain_of_none hlcX, List.mem_singleton] at hY hZ
        subst hY; subst hZ; exact absurd hlt (lt_irrefl _)
      | some K =>
        rw [greedyChain_of_some hlcX, List.mem_cons] at hY hZ
        rcases hY with rfl | hY'
        · rcases hZ with rfl | hZ'
          · exact absurd hlt (lt_irrefl _)
          · rw [greedyChain_of_some hlcX]; exact List.mem_cons_of_mem _ hZ'
        · rcases hZ with hZX | hZ'
          · subst hZX
            have hXY := greedyChain_tail_finish_gt (A := A) (I := Z)
              (by rw [greedyChain_of_some hlcX]; exact hY')
            exact absurd (lt_trans hXY hlt) (lt_irrefl _)
          · have hltm : (A.filter (fun M => K.finish < M.finish)).card < m := by
              rw [← hm]
              have hf := leftmostCompatible_finish_lt hlcX
              refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
              · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
              · exact ⟨K, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlcX, hf⟩, by simp⟩
            exact ihm _ hltm K hY' hZ' rfl
  -- If `R₁.finish < R₂.finish` (wlog), then `R₂ ∈ (greedyChain A R₁).tail`, contradicting `hp`!
  have hcontra : ∀ (U V : Interval α), U ∈ greedyChain A I → V ∈ greedyChain A I →
      U.finish < V.finish → leftmostCompatible A U = leftmostCompatible A V → False := by
    intro U V hU hV hlt hpUV
    have hVU : V ∈ greedyChain A U := hchain_sub I U V hU hV hlt
    cases hlcU : leftmostCompatible A U with
    | none =>
      rw [greedyChain_of_none hlcU, List.mem_singleton] at hVU
      exact lt_irrefl _ (hVU ▸ hlt)
    | some P =>
      rw [greedyChain_of_some hlcU, List.mem_cons] at hVU
      rcases hVU with rfl | hVP
      · exact lt_irrefl _ hlt
      · have hP_le_V : P.finish ≤ V.finish := by
          by_cases hPV : V = P
          · rw [hPV]
          · exact le_of_lt (greedyChain_finish_lt_of_ne hVP hPV)
        rw [hlcU] at hpUV
        have hV_lt_P : V.finish < P.finish := leftmostCompatible_finish_lt hpUV.symm
        exact not_lt_of_ge hP_le_V hV_lt_P
  rcases lt_trichotomy R₁.finish R₂.finish with hlt | heq | hgt
  · exact hcontra R₁ R₂ h1 h2 hlt hp
  · -- Same finish time and both in `greedyChain A I` implies equal (finishes strictly increase).
    have htail_lt : ∀ (X : Interval α), R₁ ∈ greedyChain A X → R₂ ∈ greedyChain A X → R₁ = R₂ := by
      intro X hX1 hX2
      induction hm : (A.filter (fun K => X.finish < K.finish)).card using Nat.strongRecOn
        generalizing X with
      | ind m ihm =>
        cases hlcX : leftmostCompatible A X with
        | none =>
          rw [greedyChain_of_none hlcX, List.mem_singleton] at hX1 hX2
          exact hX1.trans hX2.symm
        | some K =>
          rw [greedyChain_of_some hlcX, List.mem_cons] at hX1 hX2
          rcases hX1 with h1eq | h1' <;> rcases hX2 with h2eq | h2'
          · exact h1eq.trans h2eq.symm
          · have := greedyChain_tail_finish_gt (A := A) (I := X)
              (by rw [greedyChain_of_some hlcX]; exact h2')
            rw [← h1eq] at this
            exact absurd (heq ▸ this) (lt_irrefl _)
          · have := greedyChain_tail_finish_gt (A := A) (I := X)
              (by rw [greedyChain_of_some hlcX]; exact h1')
            rw [← h2eq] at this
            exact absurd (heq ▸ this) (lt_irrefl _)
          · have hltm : (A.filter (fun M => K.finish < M.finish)).card < m := by
              rw [← hm]
              have hf := leftmostCompatible_finish_lt hlcX
              refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
              · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
              · exact ⟨K, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlcX, hf⟩, by simp⟩
            exact ihm _ hltm K h1' h2' rfl
    exact hne (htail_lt I h1 h2)
  · exact hcontra R₂ R₁ h2 h1 hgt hp.symm

/-- Every `greedySubtreeTour A R` has no duplicate tokens. -/
theorem greedySubtreeTour_nodup {A : Finset (Interval α)} {R : Interval α} (hRA : R ∈ A) :
    (greedySubtreeTour A R).Nodup := by
  induction hn : (A.filter (fun K => K.finish < R.finish)).card using Nat.strongRecOn
    generalizing R with
  | ind n ih =>
    rw [greedySubtreeTour_eq, List.cons_append, List.nodup_cons]
    have hnot_in_ch : ∀ t, (t = .enter R ∨ t = .exit R) →
        t ∉ (greedyChildren A R).flatMap (greedySubtreeTour A) := by
      intro t ht hmem
      obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp hmem
      obtain ⟨hcA, hlc_c⟩ := mem_greedyChildren_iff.mp hc
      obtain ⟨I, _, htok, hcm⟩ := (mem_greedySubtreeTour_iff hcA t).mp htc
      have hIR : I = R := by rcases ht with rfl | rfl <;> rcases htok with h | h <;> cases h <;> rfl
      subst I
      have hcf : c.finish < R.finish := leftmostCompatible_finish_lt hlc_c
      by_cases hcR : c = R
      · exact lt_irrefl _ (hcR ▸ hcf)
      · exact lt_asymm hcf (greedyChain_finish_lt_of_ne hcm hcR)
    have hflat_nd : ((greedyChildren A R).flatMap (greedySubtreeTour A)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => ih _ (hn ▸ child_measure_lt hc) (mem_greedyChildren_iff.mp hc).1 rfl, ?_⟩
      refine (greedyChildren_pairwise_lt A R).imp_of_mem ?_
      intro c₁ c₂ hc₁ hc₂ hlt
      obtain ⟨h1A, hlc1⟩ := mem_greedyChildren_iff.mp hc₁
      obtain ⟨h2A, hlc2⟩ := mem_greedyChildren_iff.mp hc₂
      exact List.disjoint_left.mpr (greedySubtreeTour_disjoint_of_same_parent h1A h2A
        (ne_of_lt hlt) (hlc1.trans hlc2.symm))
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hnot_in_ch (.enter R) (Or.inl rfl), by intro h; cases h⟩
    · rw [List.nodup_append]
      exact ⟨hflat_nd, List.nodup_singleton _, fun x hx y hy heq => by
        rw [List.mem_singleton] at hy; subst hy; subst heq
        exact hnot_in_ch (.exit R) (Or.inr rfl) hx⟩

/-- `greedyFullTour A` has no duplicate tokens: every `I ∈ A` has a unique `.enter I` and unique
`.exit I`. -/
theorem greedyFullTour_nodup (A : Finset (Interval α)) : (greedyFullTour A).Nodup := by
  unfold greedyFullTour
  rw [List.nodup_flatMap]
  refine ⟨fun r hr => greedySubtreeTour_nodup (mem_greedyRoots_iff.mp hr).1, ?_⟩
  refine (greedyRoots_pairwise_lt A).imp_of_mem ?_
  intro r₁ r₂ hr₁ hr₂ hlt
  obtain ⟨h1A, hlc1⟩ := mem_greedyRoots_iff.mp hr₁
  obtain ⟨h2A, hlc2⟩ := mem_greedyRoots_iff.mp hr₂
  exact List.disjoint_left.mpr (greedySubtreeTour_disjoint_of_same_parent h1A h2A
    (ne_of_lt hlt) (hlc1.trans hlc2.symm))

/-! ### Exact Decomposition of `greedyFullTour A` Around Any Active Node `I` -/

/-- Helper: `c ∈ greedyChain A I` implies `greedyDepth A c ≤ greedyDepth A I`. -/
theorem greedyDepth_le_of_mem_greedyChain {A : Finset (Interval α)} {I c : Interval α}
    (hcm : c ∈ greedyChain A I) : greedyDepth A c ≤ greedyDepth A I := by
  induction hm : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind m ihm =>
    cases hlcI : leftmostCompatible A I with
    | none =>
      rw [greedyChain_of_none hlcI, List.mem_singleton] at hcm; rw [hcm]
    | some J =>
      rw [greedyChain_of_some hlcI, List.mem_cons] at hcm
      rcases hcm with rfl | hcm'
      · exact le_rfl
      · rw [greedyDepth_of_some hlcI]
        have hlt : (A.filter (fun M => J.finish < M.finish)).card < m := by
          rw [← hm]
          have hf := leftmostCompatible_finish_lt hlcI
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlcI, hf⟩, by simp⟩
        have := ihm _ hlt hcm' rfl; omega

/-- Helper: every flatMap of `greedySubtreeTour A` has total `ettDelta` sum `0`. -/
theorem flatMap_greedySubtreeTour_sum_zero (A : Finset (Interval α)) (l : List (Interval α)) :
    ((l.flatMap (greedySubtreeTour A)).map ettDelta).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      (greedySubtreeTour_balanced A x).1, ih, add_zero]

/-- Exact position & prefix-sum decomposition of `greedySubtreeTour A R` around any node `I`
with `R ∈ greedyChain A I`. -/
theorem greedySubtreeTour_decompose {A : Finset (Interval α)} {R I : Interval α}
    (hRA : R ∈ A) (hIA : I ∈ A) (hR : R ∈ greedyChain A I) :
    ∃ (pref suff : List (EttToken α)),
      greedySubtreeTour A R = pref ++ greedySubtreeTour A I ++ suff ∧
      (pref.map ettDelta).sum = ((greedyDepth A I : ℤ) - (greedyDepth A R : ℤ)) := by
  induction hn : (A.filter (fun K => K.finish < R.finish)).card using Nat.strongRecOn
    generalizing R with
  | ind n ih =>
    by_cases hIR : I = R
    · subst hIR; exact ⟨[], [], by simp, by simp⟩
    · have hmem_enter : EttToken.enter I ∈ greedySubtreeTour A R :=
        (mem_greedySubtreeTour_iff hRA _).mpr ⟨I, hIA, Or.inl rfl, hR⟩
      rw [greedySubtreeTour_eq] at hmem_enter
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_nil_iff, or_false] at hmem_enter
      rcases hmem_enter with h | ⟨c, hc, htc⟩ | h
      · cases h; exact absurd rfl hIR
      · obtain ⟨hcA, hlc_c⟩ := mem_greedyChildren_iff.mp hc
        obtain ⟨I', _, htok, hcm⟩ := (mem_greedySubtreeTour_iff hcA _).mp htc
        have hII : I' = I := by rcases htok with h | h <;> cases h; rfl
        subst hII
        obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hc
        obtain ⟨pref_c, suff_c, hdec_c, hsum_c⟩ :=
          ih _ (hn ▸ child_measure_lt hc) hcA hcm rfl
        have hdepth_c : greedyDepth A c = greedyDepth A R + 1 := greedyDepth_of_some hlc_c
        refine ⟨EttToken.enter R :: l₁.flatMap (greedySubtreeTour A) ++ pref_c,
          suff_c ++ l₂.flatMap (greedySubtreeTour A) ++ [EttToken.exit R], ?_, ?_⟩
        · rw [greedySubtreeTour_eq, hl_eq, List.flatMap_append, List.flatMap_cons, hdec_c]
          simp [List.append_assoc]
        · simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
            List.sum_append, ettDelta, flatMap_greedySubtreeTour_sum_zero, hsum_c, hdepth_c]
          omega
      · cases h

/-- Exact decomposition of `greedyFullTour A` around any `I ∈ A`: the prefix before `.enter I`
has `ettDelta` sum `greedyDepth A I - 1`. -/
theorem greedyFullTour_decompose {A : Finset (Interval α)} {I : Interval α} (hIA : I ∈ A) :
    ∃ (pref suff : List (EttToken α)),
      greedyFullTour A = pref ++ greedySubtreeTour A I ++ suff ∧
      (pref.map ettDelta).sum = (greedyDepth A I : ℤ) - 1 := by
  obtain ⟨R, hR, hRm⟩ := exists_root_in_greedyChain hIA
  obtain ⟨hRA, hlcR⟩ := mem_greedyRoots_iff.mp hR
  obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hR
  obtain ⟨pref_r, suff_r, hdec_r, hsum_r⟩ := greedySubtreeTour_decompose hRA hIA hRm
  have hdepthR : greedyDepth A R = 1 := greedyDepth_of_none hlcR
  refine ⟨l₁.flatMap (greedySubtreeTour A) ++ pref_r,
    suff_r ++ l₂.flatMap (greedySubtreeTour A), ?_, ?_⟩
  · unfold greedyFullTour
    rw [hl_eq, List.flatMap_append, List.flatMap_cons, hdec_r]
    simp [List.append_assoc]
  · simp only [List.map_append, List.sum_append, flatMap_greedySubtreeTour_sum_zero, hsum_r,
      hdepthR]
    omega

/-- Helper: unique index of any token in a `Nodup` list. -/
theorem idx_unique_of_nodup {β : Type} {l : List β} (hnd : l.Nodup) {i j : ℕ} {x : β}
    (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  have hi_lt : i < l.length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hi; cases hi
  have hj_lt : j < l.length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hj; cases hj
  rw [List.getElem?_eq_getElem hi_lt] at hi
  rw [List.getElem?_eq_getElem hj_lt] at hj
  have heq : l[i] = l[j] := Option.some.inj (hi.trans hj.symm)
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi_lt⟩)
    (a₂ := ⟨j, hj_lt⟩) heq)

/-- Exact prefix-sum formula at `.enter I` in `greedyFullTour A`: for any index `pre` with
`(greedyFullTour A)[pre]? = some (.enter I)`, `((take pre).map ettDelta).sum = greedyDepth A I - 1`,
and `pre < post` where `(greedyFullTour A)[post]? = some (.exit I)`. -/
theorem greedyFullTour_enter_exit_spec {A : Finset (Interval α)} {I : Interval α} (hIA : I ∈ A)
    {pre post : ℕ} (hpre : (greedyFullTour A)[pre]? = some (.enter I))
    (hpost : (greedyFullTour A)[post]? = some (.exit I)) :
    (((greedyFullTour A).take pre).map ettDelta).sum = (greedyDepth A I : ℤ) - 1 ∧
    pre < post ∧
    ((greedyFullTour A).take (post + 1)).drop pre = greedySubtreeTour A I := by
  obtain ⟨pref, suff, hdec, hsum⟩ := greedyFullTour_decompose hIA
  have hsub_eq := greedySubtreeTour_eq A I
  set body := (greedyChildren A I).flatMap (greedySubtreeTour A)
  have hpre_at : (greedyFullTour A)[pref.length]? = some (.enter I) := by
    rw [hdec, hsub_eq, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  have hpost_at : (greedyFullTour A)[pref.length + 1 + body.length]? = some (.exit I) := by
    have heq_list : greedyFullTour A =
        (pref ++ .enter I :: body) ++ (.exit I :: suff) := by
      rw [hdec, hsub_eq]; simp [body, List.append_assoc]
    rw [heq_list, List.getElem?_append_right (by simp; omega)]
    have hsub1 : pref.length + 1 + body.length - (pref ++ .enter I :: body).length = 0 := by
      simp; omega
    rw [hsub1]; rfl
  have hpre_eq : pre = pref.length := idx_unique_of_nodup (greedyFullTour_nodup A) hpre hpre_at
  have hpost_eq : post = pref.length + 1 + body.length :=
    idx_unique_of_nodup (greedyFullTour_nodup A) hpost hpost_at
  subst hpre_eq; subst hpost_eq
  refine ⟨?_, by omega, ?_⟩
  · rw [hdec, List.append_assoc, List.take_left]; exact hsum
  · have hlen : (greedySubtreeTour A I).length = body.length + 2 := by
      rw [hsub_eq]; simp [body]
    rw [hdec, List.take_append_of_le_length (by rw [List.length_append, hlen]; omega)]
    rw [List.take_of_length_le (by rw [List.length_append, hlen]; omega)]
    rw [List.drop_left]

/-! ### Level-Ancestor Characterization via Rightmost Prefix Sum -/

/-- Every `d'` with `1 ≤ d' ≤ greedyDepth A I` corresponds to a unique ancestor
`Anc ∈ greedyChain A I` of depth `d'`. -/
theorem exists_ancestor_at_depth {A : Finset (Interval α)} {I : Interval α} (hIA : I ∈ A)
    {d' : ℕ} (hd1 : 1 ≤ d') (hdle : d' ≤ greedyDepth A I) :
    ∃ Anc ∈ A, Anc ∈ greedyChain A I ∧ greedyDepth A Anc = d' := by
  induction hm : (A.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind m ihm =>
    by_cases heq : greedyDepth A I = d'
    · exact ⟨I, hIA, List.mem_of_head? (greedyChain_head? A I), heq⟩
    · cases hlc : leftmostCompatible A I with
      | none =>
        have := greedyDepth_of_none hlc; omega
      | some J =>
        have hdepth := greedyDepth_of_some hlc
        have hlt : (A.filter (fun M => J.finish < M.finish)).card < m := by
          rw [← hm]
          have hf := leftmostCompatible_finish_lt hlc
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
          · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hf hM.2⟩
          · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem hlc, hf⟩, by simp⟩
        obtain ⟨Anc, hAncA, hAnc_ch, hAnc_d⟩ :=
          ihm _ hlt (leftmostCompatible_mem hlc) (by omega) rfl
        exact ⟨Anc, hAncA, by rw [greedyChain_of_some hlc]; exact List.mem_cons_of_mem _ hAnc_ch,
          hAnc_d⟩

/-- **Level-ancestor Euler-tour theorem**: For `I ∈ A`, `pre` the index of `.enter I`, and any
`Anc ∈ A` with `Anc ∈ greedyChain A I` at depth `d' = greedyDepth A Anc`, the index `preAnc` of
`.enter Anc` is the **unique** largest index `j ≤ pre` with prefix `ettDelta` sum `≤ d' - 1`. -/
theorem greedyFullTour_levelAncestor {A : Finset (Interval α)} {I Anc : Interval α}
    (hIA : I ∈ A) (hAncA : Anc ∈ A) (hAnc : Anc ∈ greedyChain A I)
    {pre preAnc : ℕ}
    (hpre : (greedyFullTour A)[pre]? = some (.enter I))
    (hpreAnc : (greedyFullTour A)[preAnc]? = some (.enter Anc)) :
    preAnc ≤ pre ∧
    (((greedyFullTour A).take preAnc).map ettDelta).sum = (greedyDepth A Anc : ℤ) - 1 ∧
    (∀ j, preAnc < j → j ≤ pre →
      (greedyDepth A Anc : ℤ) ≤ (((greedyFullTour A).take j).map ettDelta).sum) := by
  obtain ⟨prefA, suffA, hdecA, hsumA⟩ := greedyFullTour_decompose hAncA
  obtain ⟨mid, suffM, hdecM, _⟩ := greedySubtreeTour_decompose hAncA hIA hAnc
  have hpreA_at : (greedyFullTour A)[prefA.length]? = some (.enter Anc) := by
    rw [hdecA, greedySubtreeTour_eq A Anc, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  have hpreI_at : (greedyFullTour A)[prefA.length + mid.length]? = some (.enter I) := by
    have hfull : greedyFullTour A =
        (prefA ++ mid) ++ greedySubtreeTour A I ++ (suffM ++ suffA) := by
      rw [hdecA, hdecM]; simp [List.append_assoc]
    rw [hfull, greedySubtreeTour_eq A I, List.append_assoc,
      List.getElem?_append_right (by rw [List.length_append])]
    have : prefA.length + mid.length - (prefA ++ mid).length = 0 := by
      rw [List.length_append]; omega
    rw [this]; simp
  have h1 : preAnc = prefA.length := idx_unique_of_nodup (greedyFullTour_nodup A) hpreAnc hpreA_at
  have h2 : pre = prefA.length + mid.length :=
    idx_unique_of_nodup (greedyFullTour_nodup A) hpre hpreI_at
  subst h1; subst h2
  refine ⟨by omega, ?_, ?_⟩
  · rw [hdecA, List.append_assoc, List.take_left]; exact hsumA
  · intro j hgt hle
    have hsub_len : mid.length < (greedySubtreeTour A Anc).length := by
      rw [hdecM, greedySubtreeTour_eq A I]; simp
    have htake : (greedyFullTour A).take j =
        prefA ++ (greedySubtreeTour A Anc).take (j - prefA.length) := by
      rw [hdecA, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega)]
    rw [htake, List.map_append, List.sum_append, hsumA]
    have hpos := (greedySubtreeTour_balanced A Anc).2.1 (j - prefA.length) (by omega) (by omega)
    omega

/-! ### Subtree Containment & Same-Layer Preorder Monotonicity (for §2.4 2D Switching) -/

/-- Exact subtree containment equivalence in `greedyFullTour A`: for `U, V ∈ A`,
`U ∈ greedyChain A V` iff `pre(U) ≤ pre(V) ∧ pre(V) ≤ post(U)`. -/
theorem greedyFullTour_subtree_iff {A : Finset (Interval α)} {U V : Interval α}
    (hUA : U ∈ A) (hVA : V ∈ A) {preU postU preV : ℕ}
    (hpreU : (greedyFullTour A)[preU]? = some (.enter U))
    (hpostU : (greedyFullTour A)[postU]? = some (.exit U))
    (hpreV : (greedyFullTour A)[preV]? = some (.enter V)) :
    U ∈ greedyChain A V ↔ preU ≤ preV ∧ preV ≤ postU := by
  obtain ⟨_, hltU, hsliceU⟩ := greedyFullTour_enter_exit_spec hUA hpreU hpostU
  have hpreV_lt : preV < (greedyFullTour A).length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hpreV; cases hpreV
  have hpostU_lt : postU < (greedyFullTour A).length := by
    by_contra h; rw [List.getElem?_eq_none (le_of_not_gt h)] at hpostU; cases hpostU
  constructor
  · intro hUch
    have hmem : EttToken.enter V ∈ greedySubtreeTour A U :=
      (mem_greedySubtreeTour_iff hUA _).mpr ⟨V, hVA, Or.inl rfl, hUch⟩
    rw [← hsliceU] at hmem
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    have hidx : (greedyFullTour A)[preU + k]? = some (.enter V) := by
      have hlen_t : ((greedyFullTour A).take (postU + 1)).length = postU + 1 := by
        rw [List.length_take]; omega
      have hsub_lt : preU + k < postU + 1 := by
        rw [List.length_drop, hlen_t] at hk_lt; omega
      have hget : (((greedyFullTour A).take (postU + 1)).drop preU)[k]'hk_lt =
          (greedyFullTour A)[preU + k]'(by omega) := by
        simp [List.getElem_drop, List.getElem_take]
      rw [List.getElem?_eq_getElem (by omega), ← hget, hk_eq]
    have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hpreV hidx
    have hlen_t : ((greedyFullTour A).take (postU + 1)).length = postU + 1 := by
      rw [List.length_take]; omega
    rw [List.length_drop, hlen_t] at hk_lt
    omega
  · rintro ⟨h1, h2⟩
    have hmem : EttToken.enter V ∈ ((greedyFullTour A).take (postU + 1)).drop preU := by
      have hk_lt : preV - preU < (((greedyFullTour A).take (postU + 1)).drop preU).length := by
        rw [List.length_drop, List.length_take]; omega
      have hget : (((greedyFullTour A).take (postU + 1)).drop preU)[preV - preU]'hk_lt =
          EttToken.enter V := by
        simp only [List.getElem_drop, List.getElem_take]
        have hadd : preU + (preV - preU) = preV := by omega
        simp only [hadd]
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem hpreV_lt]; exact hpreV)
      exact hget ▸ List.getElem_mem hk_lt
    rw [hsliceU, mem_greedySubtreeTour_iff hUA] at hmem
    obtain ⟨I', _, htok, hUch⟩ := hmem
    have hI' : I' = V := by
      rcases htok with h | h
      · exact (EttToken.enter.inj h).symm
      · cases h
    exact hI' ▸ hUch

/-- **Same-layer preorder monotonicity (§2.4, `main.tex:701-706`)**: If `U, V ∈ A` lie on the same
layer (`greedyDepth A U = greedyDepth A V`) and `U < V`, then `post(U) < pre(V)` in
`greedyFullTour A`. -/
theorem greedyFullTour_sameLayer_post_lt_pre {A : Finset (Interval α)}
    {U V : Interval α} (hUA : U ∈ A) (hVA : V ∈ A)
    (hdepth : greedyDepth A U = greedyDepth A V) (hlt : U < V)
    {postU preV : ℕ}
    (hpostU : (greedyFullTour A)[postU]? = some (.exit U))
    (hpreV : (greedyFullTour A)[preV]? = some (.enter V)) :
    postU < preV := by
  -- Helper: if `x, y ∈ l` with `x` strictly before `y` in `l`, then `last(tour x) < first(tour y)`
  -- in `l.flatMap (greedySubtreeTour A)`.
  have hflat_order : ∀ (l : List (Interval α)) (x y : Interval α),
      l.Pairwise (· < ·) → x ∈ l → y ∈ l → x < y →
      ∃ p₁ p₂ p₃, l.flatMap (greedySubtreeTour A) =
        p₁ ++ greedySubtreeTour A x ++ p₂ ++ greedySubtreeTour A y ++ p₃ := by
    intro l x y hpw hx hy hxy
    induction l with
    | nil => simp at hx
    | cons a tl ih =>
      obtain ⟨ha_lt, htl_pw⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hxy (lt_irrefl _)
        · obtain ⟨u, v, huv⟩ := List.append_of_mem hy'
          refine ⟨[], u.flatMap (greedySubtreeTour A), v.flatMap (greedySubtreeTour A), ?_⟩
          rw [List.flatMap_cons, huv, List.flatMap_append, List.flatMap_cons]
          simp [List.append_assoc]
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd (lt_trans (ha_lt x hx') hxy) (lt_irrefl _)
        · obtain ⟨p₁, p₂, p₃, hrec⟩ := ih htl_pw hx' hy'
          refine ⟨greedySubtreeTour A a ++ p₁, p₂, p₃, ?_⟩
          rw [List.flatMap_cons, hrec]; simp [List.append_assoc]
  -- Show `∃ p₁ p₂ p₃, greedyFullTour A = p₁ ++ tour U ++ p₂ ++ tour V ++ p₃` by induction on depth!
  have hsep_aux : ∀ (d : ℕ) (U V : Interval α),
      U ∈ A → V ∈ A → greedyDepth A U = d → greedyDepth A V = d → U < V →
      ∃ p₁ p₂ p₃, greedyFullTour A =
        p₁ ++ greedySubtreeTour A U ++ p₂ ++ greedySubtreeTour A V ++ p₃ := by
    intro d
    induction d with
    | zero => intro U _ _ _ hdU; exact absurd (hdU ▸ one_le_greedyDepth A U) (by omega)
    | succ d' ih =>
      intro U V hUA hVA hdU hdV hlt
      cases hlcU : leftmostCompatible A U with
      | none =>
        have h1 : greedyDepth A U = 1 := greedyDepth_of_none hlcU
        have hlcV : leftmostCompatible A V = none := by
          cases h : leftmostCompatible A V with
          | none => rfl
          | some W =>
            have := greedyDepth_of_some h
            have := one_le_greedyDepth A W
            omega
        exact hflat_order (greedyRoots A) U V (greedyRoots_pairwise_lt A)
          (mem_greedyRoots_iff.mpr ⟨hUA, hlcU⟩) (mem_greedyRoots_iff.mpr ⟨hVA, hlcV⟩) hlt
      | some PU =>
        have h1 : greedyDepth A U = greedyDepth A PU + 1 := greedyDepth_of_some hlcU
        have hge2 : 2 ≤ greedyDepth A V := by
          have := one_le_greedyDepth A PU; omega
        cases hlcV : leftmostCompatible A V with
        | none => have := greedyDepth_of_none hlcV; omega
        | some PV =>
          have h2 : greedyDepth A V = greedyDepth A PV + 1 := greedyDepth_of_some hlcV
          have hPU_le_PV : PU ≤ PV := by
            obtain ⟨J, hJ, hJle⟩ :=
              leftmostCompatible_mono (Interval.finish_le_of_le (le_of_lt hlt)) hlcV
            rw [hlcU] at hJ; cases hJ; exact hJle
          rcases eq_or_lt_of_le hPU_le_PV with rfl | hP_lt
          · obtain ⟨prefP, suffP, hdecP, _⟩ :=
              greedyFullTour_decompose (leftmostCompatible_mem hlcU)
            obtain ⟨q₁, q₂, q₃, hch⟩ := hflat_order (greedyChildren A PU) U V
              (greedyChildren_pairwise_lt A PU)
              (mem_greedyChildren_iff.mpr ⟨hUA, hlcU⟩)
              (mem_greedyChildren_iff.mpr ⟨hVA, hlcV⟩) hlt
            refine ⟨prefP ++ EttToken.enter PU :: q₁, q₂, q₃ ++ [EttToken.exit PU] ++ suffP, ?_⟩
            rw [hdecP, greedySubtreeTour_eq A PU, hch]
            simp [List.append_assoc]
          · obtain ⟨q₁, q₂, q₃, hPsep⟩ := ih PU PV (leftmostCompatible_mem hlcU)
              (leftmostCompatible_mem hlcV) (by omega) (by omega) hP_lt
            have hPU_mem : PU ∈ greedyChain A U := by
              rw [greedyChain_of_some hlcU]
              exact List.mem_cons_of_mem _ (List.mem_of_head? (greedyChain_head? A PU))
            have hPV_mem : PV ∈ greedyChain A V := by
              rw [greedyChain_of_some hlcV]
              exact List.mem_cons_of_mem _ (List.mem_of_head? (greedyChain_head? A PV))
            obtain ⟨u₁, u₂, hu, _⟩ :=
              greedySubtreeTour_decompose (leftmostCompatible_mem hlcU) hUA hPU_mem
            obtain ⟨v₁, v₂, hv, _⟩ :=
              greedySubtreeTour_decompose (leftmostCompatible_mem hlcV) hVA hPV_mem
            refine ⟨q₁ ++ u₁, u₂ ++ q₂ ++ v₁, v₂ ++ q₃, ?_⟩
            rw [hPsep, hu, hv]
            simp [List.append_assoc]
  obtain ⟨p₁, p₂, p₃, hdec⟩ := hsep_aux (greedyDepth A U) U V hUA hVA rfl hdepth.symm hlt
  have hsubU := greedySubtreeTour_eq A U
  have hsubV := greedySubtreeTour_eq A V
  set bU := (greedyChildren A U).flatMap (greedySubtreeTour A)
  have hpost_at : (greedyFullTour A)[p₁.length + 1 + bU.length]? = some (.exit U) := by
    have heq_l : greedyFullTour A =
        (p₁ ++ .enter U :: bU) ++ (.exit U :: (p₂ ++ greedySubtreeTour A V ++ p₃)) := by
      rw [hdec, hsubU]; simp [bU, List.append_assoc]
    rw [heq_l, List.getElem?_append_right (by simp; omega)]
    have hsub1 : p₁.length + 1 + bU.length - (p₁ ++ .enter U :: bU).length = 0 := by simp; omega
    rw [hsub1]; rfl
  have hpre_at : (greedyFullTour A)[p₁.length + (greedySubtreeTour A U).length + p₂.length]? =
      some (.enter V) := by
    have heq_assoc : greedyFullTour A =
        (p₁ ++ greedySubtreeTour A U ++ p₂) ++ (.enter V ::
          ((greedyChildren A V).flatMap (greedySubtreeTour A) ++ [.exit V] ++ p₃)) := by
      rw [hdec, hsubV]; simp [List.append_assoc]
    rw [heq_assoc, List.getElem?_append_right (by simp [List.length_append]; omega)]
    have hsub : p₁.length + (greedySubtreeTour A U).length + p₂.length -
        (p₁ ++ greedySubtreeTour A U ++ p₂).length = 0 := by simp [List.length_append]; omega
    rw [hsub]; rfl
  have h1 := idx_unique_of_nodup (greedyFullTour_nodup A) hpostU hpost_at
  have h2 := idx_unique_of_nodup (greedyFullTour_nodup A) hpreV hpre_at
  have hlenU : (greedySubtreeTour A U).length = bU.length + 2 := by rw [hsubU]; simp [bU]
  omega

end EulerTour

end Papers.arxiv_2203_14310


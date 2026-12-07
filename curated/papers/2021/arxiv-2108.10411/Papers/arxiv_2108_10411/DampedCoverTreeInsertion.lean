module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10411.DampedCoverTree

/-!
# Insertion Algorithms and Covering-Fraction Updates for the Damped Cover Tree

Formalization under standard Lean axioms of the single-level and top-down recursive Damped Cover
Tree (DCT) insertion operations (`CanInsertChild`, `insertChildAt`, `insertDescend`), invariant
preservation proofs (`insertChildAt_isWellFormed`, `insertDescend_isWellFormed`), covering-fraction
update step (`updateCoverFraction`), and multi-level insertion non-vacuity witnesses from Andreas
Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and Alexander Cloninger, *StreaMRAK a
Streaming Multi-Resolution Adaptive Kernel Algorithm* (`arXiv:2108.10411v1`).

## Main declarations

- **Single-level and top-down insertion**:
  - `DampedCoverTree.CanInsertChild`, `DampedCoverTree.canInsertChild_def`,
    `DampedCoverTree.canInsertChild_iff_forall_dist`
  - `DampedCoverTree.insertChildAt`, `DampedCoverTree.insertChildAt_def`,
    `DampedCoverTree.insertChildAt_of_not_canInsertChild`,
    `DampedCoverTree.insertChildAt_maxLevel_of_canInsertChild`,
    `DampedCoverTree.insertChildAt_maxLevel_succ_of_canInsertChild`,
    `DampedCoverTree.mem_children_insertChildAt_of_canInsertChild`,
    `DampedCoverTree.insertChildAt_isWellFormed`
  - `DampedCoverTree.insertDescend`, `DampedCoverTree.insertDescend_eq_insertChildAt`,
    `DampedCoverTree.insertDescend_eq_insertChildAt_succ`, `DampedCoverTree.insertDescend_eq_step`,
    `DampedCoverTree.insertDescend_isWellFormed`
- **Covering-fraction update**:
  - `Papers.arxiv_2108_10411.updateCoverFraction`, `updateCoverFraction_def`,
    `updateCoverFraction_true`, `updateCoverFraction_false`, `updateCoverFraction_eq_cfEstimator`,
    `updateCoverFraction_cfEstimator_succ`
- **Multi-level insertion non-vacuity witnesses**:
  - `Papers.arxiv_2108_10411.witnessTop`, `witnessTree_canInsertChild_top`,
    `witnessTree_insertChildAt_top_isWellFormed`
  - `Papers.arxiv_2108_10411.rootOnlyTree`, `rootOnlyTree_isWellFormed`,
    `rootOnlyTree_canInsertChild`, `rootOnlyTree_insertChildAt_maxLevel`,
    `rootOnlyTree_insertChildAt_isWellFormed`
  - `witnessTree_canInsertChild_right`, `witnessTree_insertChildAt_right_isWellFormed`,
    `witnessTree_insertDescend_right`, `witnessTree_canInsertChild_grandchild`,
    `witnessTree_insertChildAt_grandchild_maxLevel`

## Source correspondence

- `manuscript.tex`, Section 3.1 (`\label{subsection:DCT_construction}`, lines 315–345):
  sequential top-down insertion respecting `(I1)`–`(I3)` and running-average covering-fraction
  update.
- `Appendix.tex`, Appendix A:
  - Algorithm A.1 (`\label{alg:DampedCoverTree}`, lines 21–45):
    `DampedCoverTree.CanInsertChild`, `DampedCoverTree.insertChildAt`,
    `DampedCoverTree.insertChildAt_isWellFormed`, `DampedCoverTree.insertDescend`,
    `DampedCoverTree.insertDescend_isWellFormed`.
  - Algorithm A.3 (`\label{alg:updateCoverFraction}`, lines 69–79):
    `updateCoverFraction`, `updateCoverFraction_eq_cfEstimator`,
    `updateCoverFraction_cfEstimator_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_10411

noncomputable section

namespace DampedCoverTree

variable {D : ℕ}

/-! ### Single-Level and Top-Down Insertion -/

/-- Admissibility condition for inserting a new point `q` at level `l + 1` with parent `p` in `T`:
`p` lies in `T.coverSet l`, `q` is not already in `T.coverSet (l + 1)`, `‖q - p‖ < r_l`, the
parent-damping requirement from `(I3)` holds (`True` at the root `l = 0`, and
`T.dampingThreshold ≤ T.nodeCoveringFraction k (T.parent k p)` when `l = k + 1`), and `q` is
separated by strictly more than `r_{l+1}` from all nodes in `T.coverSet (l + 1)`. -/
def CanInsertChild (T : DampedCoverTree D) (l : ℕ) (p q : EuclideanSpace ℝ (Fin D)) : Prop :=
  p ∈ T.coverSet l ∧
  q ∉ T.coverSet (l + 1) ∧
  ‖q - p‖ < levelRadius T.rootRadius l ∧
  (match l with
  | 0 => True
  | k + 1 => T.dampingThreshold ≤ T.nodeCoveringFraction k (T.parent k p)) ∧
  ∀ u ∈ T.coverSet (l + 1), u ≠ q → levelRadius T.rootRadius (l + 1) < ‖q - u‖

/-- Unfolding lemma for `DampedCoverTree.CanInsertChild`. -/
theorem canInsertChild_def (T : DampedCoverTree D) (l : ℕ) (p q : EuclideanSpace ℝ (Fin D)) :
    T.CanInsertChild l p q ↔
      p ∈ T.coverSet l ∧
      q ∉ T.coverSet (l + 1) ∧
      ‖q - p‖ < levelRadius T.rootRadius l ∧
      (match l with
      | 0 => True
      | k + 1 => T.dampingThreshold ≤ T.nodeCoveringFraction k (T.parent k p)) ∧
      ∀ u ∈ T.coverSet (l + 1), u ≠ q → levelRadius T.rootRadius (l + 1) < ‖q - u‖ :=
  Iff.rfl

/-- Since `0 < levelRadius T.rootRadius (l + 1)`, `CanInsertChild T l p q` is equivalent to
requiring `levelRadius T.rootRadius (l + 1) < ‖q - u‖` for every `u ∈ T.coverSet (l + 1)`. -/
theorem canInsertChild_iff_forall_dist (T : DampedCoverTree D) (l : ℕ)
    (p q : EuclideanSpace ℝ (Fin D)) :
    T.CanInsertChild l p q ↔
      p ∈ T.coverSet l ∧
      ‖q - p‖ < levelRadius T.rootRadius l ∧
      (match l with
      | 0 => True
      | k + 1 => T.dampingThreshold ≤ T.nodeCoveringFraction k (T.parent k p)) ∧
      ∀ u ∈ T.coverSet (l + 1), levelRadius T.rootRadius (l + 1) < ‖q - u‖ := by
  refine ⟨fun ⟨hp, _, hqp, hcf, hsep⟩ ↦ ⟨hp, hqp, hcf, fun u hu ↦ ?_⟩,
    fun ⟨hp, hqp, hcf, hsep⟩ ↦ ⟨hp, fun hq ↦ ?_, hqp, hcf, fun u hu _ ↦ hsep u hu⟩⟩
  · by_cases huq : u = q
    · exact False.elim (‹q ∉ T.coverSet (l + 1)› (huq ▸ hu))
    · exact hsep u hu huq
  · have hlt := hsep q hq
    rw [sub_self, norm_zero] at hlt
    exact (levelRadius_pos T.rootRadius_pos (l + 1)).not_gt hlt

/-- Insert `q` into `T.coverSet (l + 1)` with parent `p` when `T.CanInsertChild l p q` holds,
updating `maxLevel` to `max T.maxLevel (l + 1)` and `parent l q` to `p` while leaving all other
levels and parent assignments unchanged; otherwise return `T` unchanged. -/
def insertChildAt (T : DampedCoverTree D) (l : ℕ) (p q : EuclideanSpace ℝ (Fin D)) :
    DampedCoverTree D :=
  @dite (DampedCoverTree D) (T.CanInsertChild l p q) (Classical.propDecidable _)
    (fun _hc ↦
      { rootRadius := T.rootRadius
        rootRadius_pos := T.rootRadius_pos
        dampingThreshold := T.dampingThreshold
        dampingThreshold_pos := T.dampingThreshold_pos
        dampingThreshold_lt_one := T.dampingThreshold_lt_one
        maxLevel := max T.maxLevel (l + 1)
        coverSet := fun k ↦ if k = l + 1 then insert q (T.coverSet (l + 1)) else T.coverSet k
        coverSet_root_card := by
          simp [T.coverSet_root_card]
        coverSet_eq_empty_of_gt := fun k hk ↦ by
          have hk₁ : T.maxLevel < k := lt_of_le_of_lt (le_max_left _ _) hk
          have hk₂ : l + 1 < k := lt_of_le_of_lt (le_max_right _ _) hk
          simp [hk₂.ne', T.coverSet_eq_empty_of_gt k hk₁]
        parent := fun k u ↦ if k = l ∧ u = q then p else T.parent k u })
    (fun _ ↦ T)

/-- Unfolding lemma for `DampedCoverTree.insertChildAt`. -/
theorem insertChildAt_def (T : DampedCoverTree D) (l : ℕ) (p q : EuclideanSpace ℝ (Fin D)) :
    T.insertChildAt l p q =
      @dite (DampedCoverTree D) (T.CanInsertChild l p q) (Classical.propDecidable _)
        (fun _hc ↦
          { rootRadius := T.rootRadius
            rootRadius_pos := T.rootRadius_pos
            dampingThreshold := T.dampingThreshold
            dampingThreshold_pos := T.dampingThreshold_pos
            dampingThreshold_lt_one := T.dampingThreshold_lt_one
            maxLevel := max T.maxLevel (l + 1)
            coverSet := fun k ↦ if k = l + 1 then insert q (T.coverSet (l + 1)) else T.coverSet k
            coverSet_root_card := by simp [T.coverSet_root_card]
            coverSet_eq_empty_of_gt := fun k hk ↦ by
              have hk₁ : T.maxLevel < k := lt_of_le_of_lt (le_max_left _ _) hk
              have hk₂ : l + 1 < k := lt_of_le_of_lt (le_max_right _ _) hk
              simp [hk₂.ne', T.coverSet_eq_empty_of_gt k hk₁]
            parent := fun k u ↦ if k = l ∧ u = q then p else T.parent k u })
        (fun _ ↦ T) :=
  rfl

/-- When `T.CanInsertChild l p q` fails, `insertChildAt` returns `T` unchanged. -/
theorem insertChildAt_of_not_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : ¬ T.CanInsertChild l p q) :
    T.insertChildAt l p q = T := by
  rw [insertChildAt, dite_eq_right_of_eq_false (eq_false hc)]

/-- When `T.CanInsertChild l p q` holds, `insertChildAt` updates `maxLevel` to
`max T.maxLevel (l + 1)`. -/
theorem insertChildAt_maxLevel_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) :
    (T.insertChildAt l p q).maxLevel = max T.maxLevel (l + 1) := by
  rw [insertChildAt, dite_eq_left_of_eq_true (eq_true hc)]

/-- When `T.CanInsertChild T.maxLevel p q` holds, inserting `q` under a node at `T.maxLevel`
increases `maxLevel` by `1`. -/
theorem insertChildAt_maxLevel_succ_of_canInsertChild {T : DampedCoverTree D}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild T.maxLevel p q) :
    (T.insertChildAt T.maxLevel p q).maxLevel = T.maxLevel + 1 := by
  rw [insertChildAt_maxLevel_of_canInsertChild hc, max_eq_right (Nat.le_succ T.maxLevel)]

private lemma insertChildAt_rootRadius_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) :
    (T.insertChildAt l p q).rootRadius = T.rootRadius := by
  rw [insertChildAt, dite_eq_left_of_eq_true (eq_true hc)]

private lemma insertChildAt_dampingThreshold_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) :
    (T.insertChildAt l p q).dampingThreshold = T.dampingThreshold := by
  rw [insertChildAt, dite_eq_left_of_eq_true (eq_true hc)]

private lemma insertChildAt_coverSet_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) (k : ℕ) :
    (T.insertChildAt l p q).coverSet k =
      if k = l + 1 then insert q (T.coverSet (l + 1)) else T.coverSet k := by
  rw [insertChildAt, dite_eq_left_of_eq_true (eq_true hc)]

private lemma insertChildAt_parent_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin D)) :
    (T.insertChildAt l p q).parent k u =
      if k = l ∧ u = q then p else T.parent k u := by
  rw [insertChildAt, dite_eq_left_of_eq_true (eq_true hc)]

private lemma insertChildAt_children_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) (k : ℕ)
    (a : EuclideanSpace ℝ (Fin D)) :
    (T.insertChildAt l p q).children k a =
      if k = l ∧ a = p then insert q (T.children l p) else T.children k a := by
  classical
  ext x
  rw [mem_children_iff, insertChildAt_coverSet_of_canInsertChild hc,
    insertChildAt_parent_of_canInsertChild hc]
  by_cases hkl : k = l
  · subst hkl
    by_cases hap : a = p
    · subst hap
      simp only [↓reduceIte, Finset.mem_insert, true_and]
      by_cases hxq : x = q
      · rw [hxq]
        simp
      · simp [hxq]
    · simp only [↓reduceIte, Finset.mem_insert, true_and, hap, and_false]
      by_cases hxq : x = q
      · rw [hxq]
        have hnot : q ∉ T.children k a := fun h ↦ hc.2.1 (T.children_subset_coverSet k a h)
        simp [Ne.symm hap, hnot]
      · simp [hxq]
  · simp [hkl]

/-- When `T.CanInsertChild l p q` holds, `q` becomes a level-`l` child of `p` in
`T.insertChildAt l p q`. -/
theorem mem_children_insertChildAt_of_canInsertChild {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)} (hc : T.CanInsertChild l p q) :
    q ∈ (T.insertChildAt l p q).children l p := by
  rw [insertChildAt_children_of_canInsertChild hc]
  simp

/-- Single-level insertion `T.insertChildAt l p q` preserves well-formedness (`(I1)`, `(I2)`,
and `(I3)`). -/
theorem insertChildAt_isWellFormed {T : DampedCoverTree D} (hT : T.IsWellFormed) (l : ℕ)
    (p q : EuclideanSpace ℝ (Fin D)) :
    (T.insertChildAt l p q).IsWellFormed := by
  by_cases hc : T.CanInsertChild l p q
  · rcases hT with ⟨hcov, hsep, hdamp⟩
    rcases hc with ⟨hp_mem, hq_notMem, hqp_dist, hp_cf, hq_sep⟩
    have hc' : T.CanInsertChild l p q := ⟨hp_mem, hq_notMem, hqp_dist, hp_cf, hq_sep⟩
    have hrad := insertChildAt_rootRadius_of_canInsertChild hc'
    have hthresh := insertChildAt_dampingThreshold_of_canInsertChild hc'
    have hcov' : (T.insertChildAt l p q).HasCoveringInvariant := by
      intro k x hx
      rw [insertChildAt_coverSet_of_canInsertChild hc'] at hx
      by_cases hkl : k = l
      · subst hkl
        have hlne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
        simp only [insertChildAt_coverSet_of_canInsertChild hc',
          insertChildAt_parent_of_canInsertChild hc', hrad, ↓reduceIte, hlne, true_and]
        simp only [↓reduceIte, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp only [↓reduceIte]
          refine ⟨hp_mem, ?_⟩
          simpa [norm_sub_rev] using hqp_dist
        · have hxq : x ≠ q := fun h ↦ hq_notMem (h ▸ hx)
          simpa [hxq] using hcov k x hx
      · have hsucc : k + 1 ≠ l + 1 := Nat.succ_ne_succ_iff.mpr hkl
        simp only [hsucc, ↓reduceIte] at hx
        have hsub_k : T.coverSet k ⊆ (T.insertChildAt l p q).coverSet k := by
          rw [insertChildAt_coverSet_of_canInsertChild hc']
          split_ifs with hkl1
          · rw [hkl1]
            exact Finset.subset_insert _ _
          · exact Finset.Subset.rfl
        rw [insertChildAt_parent_of_canInsertChild hc', hrad]
        simp only [hkl, false_and, ↓reduceIte]
        exact ⟨hsub_k (hcov k x hx).1, (hcov k x hx).2⟩
    have hsep' : (T.insertChildAt l p q).HasSeparationInvariant := by
      intro k x hx y hy hxy
      rw [insertChildAt_coverSet_of_canInsertChild hc'] at hx hy
      rw [hrad]
      by_cases hkl : k = l + 1
      · subst hkl
        simp only [↓reduceIte, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact False.elim (hxy rfl)
        · exact hq_sep y hy hxy.symm
        · simpa [norm_sub_rev] using hq_sep x hx hxy
        · exact hsep (l + 1) x hx y hy hxy
      · simp only [hkl, ↓reduceIte] at hx hy
        exact hsep k x hx y hy hxy
    have hdamp' : (T.insertChildAt l p q).HasDampingInvariant := by
      intro k a ha b hb hlt
      have hch_k := insertChildAt_children_of_canInsertChild hc' k a
      have hch_k1 := insertChildAt_children_of_canInsertChild hc' (k + 1) b
      rw [hthresh] at hlt
      by_cases h1 : k = l
      · subst h1
        have hk_ne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
        rw [insertChildAt_coverSet_of_canInsertChild hc'] at ha
        have ha' : a ∈ T.coverSet k := by simpa [hk_ne] using ha
        by_cases hap : a = p
        · subst hap
          have hsub : T.children k a ⊆ (T.insertChildAt k a q).children k a := by
            rw [hch_k]
            simp
          have hmono : T.nodeCoveringFraction k a ≤
              (T.insertChildAt k a q).nodeCoveringFraction k a := by
            simp only [nodeCoveringFraction_def, hrad]
            exact coveringFraction_mono hsub
          have hlt_orig : T.nodeCoveringFraction k a < T.dampingThreshold :=
            lt_of_le_of_lt hmono hlt
          rw [hch_k] at hb
          simp only [and_self, ↓reduceIte, Finset.mem_insert] at hb
          rw [hch_k1]
          have hne_succ : k + 1 ≠ k := Nat.succ_ne_self k
          simp only [hne_succ, false_and, ↓reduceIte]
          rcases hb with rfl | hb'
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [mem_children_iff] at hx
            exact hq_notMem (hx.2 ▸ hcov.parent_mem_coverSet hx.1)
          · exact hdamp k a ha' b hb' hlt_orig
        · have hb' : b ∈ T.children k a := by
            rw [hch_k] at hb
            simpa [hap] using hb
          have hcf_eq : (T.insertChildAt k p q).nodeCoveringFraction k a =
              T.nodeCoveringFraction k a := by
            simp only [nodeCoveringFraction_def, hrad, hch_k, hap, and_false, ↓reduceIte]
          rw [hcf_eq] at hlt
          rw [hch_k1]
          simp [hdamp k a ha' b hb' hlt]
      · by_cases h2 : k + 1 = l
        · have hne_k : k ≠ l + 1 := by omega
          rw [insertChildAt_coverSet_of_canInsertChild hc'] at ha
          have ha' : a ∈ T.coverSet k := by simpa [hne_k] using ha
          have hb' : b ∈ T.children k a := by
            rw [hch_k] at hb
            simpa [h1] using hb
          have hcf_eq : (T.insertChildAt l p q).nodeCoveringFraction k a =
              T.nodeCoveringFraction k a := by
            simp only [nodeCoveringFraction_def, hrad, hch_k, h1, false_and, ↓reduceIte]
          rw [hcf_eq] at hlt
          have hdb : T.children (k + 1) b = ∅ := hdamp k a ha' b hb' hlt
          by_cases hbp : b = p
          · have hp_par : T.parent k p = a := (mem_children_iff.mp (hbp ▸ hb')).2
            have hp_cf' : T.dampingThreshold ≤ T.nodeCoveringFraction k (T.parent k p) := by
              rw [← h2] at hp_cf
              exact hp_cf
            rw [hp_par] at hp_cf'
            linarith
          · rw [hch_k1]
            simp [hbp, hdb]
        · by_cases h3 : k = l + 1
          · subst h3
            rw [insertChildAt_coverSet_of_canInsertChild hc'] at ha
            simp only [↓reduceIte, Finset.mem_insert] at ha
            have hne_l1 : l + 1 ≠ l := Nat.succ_ne_self l
            have hne_l2 : l + 2 ≠ l := by omega
            rcases ha with rfl | ha'
            · rw [hch_k] at hb
              simp only [hne_l1, false_and, ↓reduceIte, mem_children_iff] at hb
              exact False.elim (hq_notMem (hb.2 ▸ hcov.parent_mem_coverSet hb.1))
            · have hb' : b ∈ T.children (l + 1) a := by
                rw [hch_k] at hb
                simpa [hne_l1] using hb
              have hcf_eq : (T.insertChildAt l p q).nodeCoveringFraction (l + 1) a =
                  T.nodeCoveringFraction (l + 1) a := by
                simp only [nodeCoveringFraction_def, hrad, hch_k, hne_l1, false_and, ↓reduceIte]
              rw [hcf_eq] at hlt
              rw [hch_k1]
              simp [hne_l2, hdamp (l + 1) a ha' b hb' hlt]
          · have hne_k : k ≠ l + 1 := h3
            rw [insertChildAt_coverSet_of_canInsertChild hc'] at ha
            have ha' : a ∈ T.coverSet k := by simpa [hne_k] using ha
            have hb' : b ∈ T.children k a := by
              rw [hch_k] at hb
              simpa [h1] using hb
            have hcf_eq : (T.insertChildAt l p q).nodeCoveringFraction k a =
                T.nodeCoveringFraction k a := by
              simp only [nodeCoveringFraction_def, hrad, hch_k, h1, false_and, ↓reduceIte]
            rw [hcf_eq] at hlt
            rw [hch_k1]
            simp [h2, hdamp k a ha' b hb' hlt]
    exact ⟨hcov', hsep', hdamp'⟩
  · simpa [insertChildAt_of_not_canInsertChild hc] using hT

/-- Top-down recursive insertion descent corresponding to Algorithm A.1 (`INSERT(q, p, l)`).
Starting at node `p` at level `l`, if some child `c ∈ T.children l p` satisfies
`‖q - c‖ < r_{l+1}`, it either recurses into `c` when `c` already has children or inserts `q`
under `c` via `T.insertChildAt (l + 1) c q` when `c` is a leaf; otherwise it inserts `q` under
`p` via `T.insertChildAt l p q`. -/
def insertDescend (T : DampedCoverTree D) (l : ℕ)
    (p q : EuclideanSpace ℝ (Fin D)) : DampedCoverTree D :=
  @dite (DampedCoverTree D)
    (∃ c ∈ T.children l p, ‖q - c‖ < levelRadius T.rootRadius (l + 1))
    (Classical.propDecidable _)
    (fun h ↦
      let c := Classical.choose h
      @dite (DampedCoverTree D) ((T.children (l + 1) c).Nonempty) (Classical.propDecidable _)
        (fun hne ↦ T.insertDescend (l + 1) c q)
        (fun _ ↦ T.insertChildAt (l + 1) c q))
    (fun _ ↦ T.insertChildAt l p q)
termination_by T.maxLevel - l
decreasing_by
  have hlt : l + 1 < T.maxLevel := by
    by_contra hle
    exact hne.ne_empty (T.children_eq_empty_of_maxLevel_le (not_lt.mp hle) _)
  omega

/-- When no child `c ∈ T.children l p` covers `q` within `r_{l+1}`, `insertDescend` reduces to
single-level insertion `T.insertChildAt l p q`. -/
theorem insertDescend_eq_insertChildAt {T : DampedCoverTree D} {l : ℕ}
    {p q : EuclideanSpace ℝ (Fin D)}
    (hno : ∀ c ∈ T.children l p, ¬ ‖q - c‖ < levelRadius T.rootRadius (l + 1)) :
    T.insertDescend l p q = T.insertChildAt l p q := by
  have hnot : ¬ ∃ c ∈ T.children l p, ‖q - c‖ < levelRadius T.rootRadius (l + 1) :=
    fun ⟨c, hc, hdist⟩ ↦ hno c hc hdist
  rw [insertDescend, dite_eq_right_of_eq_false (eq_false hnot)]

/-- When `c` is the unique child of `p` at level `l` within `r_{l+1}` of `q` and `c` is a leaf
(`T.children (l + 1) c = ∅`), `insertDescend` inserts `q` under `c` via
`T.insertChildAt (l + 1) c q`. -/
theorem insertDescend_eq_insertChildAt_succ {T : DampedCoverTree D} {l : ℕ}
    {p c q : EuclideanSpace ℝ (Fin D)} (hc : c ∈ T.children l p)
    (hdist : ‖q - c‖ < levelRadius T.rootRadius (l + 1))
    (huniq : ∀ c' ∈ T.children l p, ‖q - c'‖ < levelRadius T.rootRadius (l + 1) → c' = c)
    (hemp : T.children (l + 1) c = ∅) :
    T.insertDescend l p q = T.insertChildAt (l + 1) c q := by
  have hex : ∃ c' ∈ T.children l p, ‖q - c'‖ < levelRadius T.rootRadius (l + 1) :=
    ⟨c, hc, hdist⟩
  have hc' := Classical.choose_spec hex
  have heq : Classical.choose hex = c := huniq _ hc'.1 hc'.2
  have hnot : ¬ (T.children (l + 1) c).Nonempty := by
    rw [hemp]
    exact Finset.not_nonempty_empty
  rw [insertDescend, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  rw [heq, dite_eq_right_of_eq_false (eq_false hnot)]

/-- When `c` is the unique child of `p` at level `l` within `r_{l+1}` of `q` and `c` already has
children, `insertDescend` steps to `T.insertDescend (l + 1) c q`. -/
theorem insertDescend_eq_step {T : DampedCoverTree D} {l : ℕ}
    {p c q : EuclideanSpace ℝ (Fin D)} (hc : c ∈ T.children l p)
    (hdist : ‖q - c‖ < levelRadius T.rootRadius (l + 1))
    (huniq : ∀ c' ∈ T.children l p, ‖q - c'‖ < levelRadius T.rootRadius (l + 1) → c' = c)
    (hne : (T.children (l + 1) c).Nonempty) :
    T.insertDescend l p q = T.insertDescend (l + 1) c q := by
  have hex : ∃ c' ∈ T.children l p, ‖q - c'‖ < levelRadius T.rootRadius (l + 1) :=
    ⟨c, hc, hdist⟩
  have hc' := Classical.choose_spec hex
  have heq : Classical.choose hex = c := huniq _ hc'.1 hc'.2
  conv_lhs => rw [insertDescend, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  rw [heq, dite_eq_left_of_eq_true (eq_true hne)]

/-- Top-down recursive insertion `T.insertDescend l p q` preserves well-formedness (`(I1)`,
`(I2)`, and `(I3)`). -/
theorem insertDescend_isWellFormed {T : DampedCoverTree D} (hT : T.IsWellFormed) (l : ℕ)
    (p q : EuclideanSpace ℝ (Fin D)) :
    (T.insertDescend l p q).IsWellFormed := by
  have hrec : ∀ d l p, T.maxLevel - l ≤ d → (T.insertDescend l p q).IsWellFormed := by
    intro d
    induction d with
    | zero =>
      intro l p hd
      by_cases h : ∃ c ∈ T.children l p, ‖q - c‖ < levelRadius T.rootRadius (l + 1)
      · rw [insertDescend, dite_eq_left_of_eq_true (eq_true h)]
        dsimp only
        by_cases hne : (T.children (l + 1) (Classical.choose h)).Nonempty
        · have hlt : l + 1 < T.maxLevel := by
            by_contra hle
            exact hne.ne_empty (T.children_eq_empty_of_maxLevel_le (not_lt.mp hle) _)
          omega
        · rw [dite_eq_right_of_eq_false (eq_false hne)]
          exact insertChildAt_isWellFormed hT _ _ _
      · rw [insertDescend, dite_eq_right_of_eq_false (eq_false h)]
        exact insertChildAt_isWellFormed hT _ _ _
    | succ d ih =>
      intro l p hd
      by_cases h : ∃ c ∈ T.children l p, ‖q - c‖ < levelRadius T.rootRadius (l + 1)
      · rw [insertDescend, dite_eq_left_of_eq_true (eq_true h)]
        dsimp only
        by_cases hne : (T.children (l + 1) (Classical.choose h)).Nonempty
        · rw [dite_eq_left_of_eq_true (eq_true hne)]
          have hlt : l + 1 < T.maxLevel := by
            by_contra hle
            exact hne.ne_empty (T.children_eq_empty_of_maxLevel_le (not_lt.mp hle) _)
          exact ih (l + 1) (Classical.choose h) (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false hne)]
          exact insertChildAt_isWellFormed hT _ _ _
      · rw [insertDescend, dite_eq_right_of_eq_false (eq_false h)]
        exact insertChildAt_isWellFormed hT _ _ _
  exact hrec (T.maxLevel - l) l p le_rfl

end DampedCoverTree

/-! ### Covering-Fraction Update Step (Algorithm A.3) -/

/-- Single-step update of a node's covering-fraction estimate with step weight `α` and boolean
indicator `found` (`true` when a potential parent was found, `false` otherwise). -/
def updateCoverFraction (α cf : ℝ) (found : Bool) : ℝ :=
  if found then (1 - α) * cf + α else (1 - α) * cf

/-- Unfolding lemma for `updateCoverFraction`. -/
theorem updateCoverFraction_def (α cf : ℝ) (found : Bool) :
    updateCoverFraction α cf found =
      if found then (1 - α) * cf + α else (1 - α) * cf :=
  rfl

/-- Evaluation of `updateCoverFraction` when `found = true`. -/
@[simp]
theorem updateCoverFraction_true (α cf : ℝ) :
    updateCoverFraction α cf true = (1 - α) * cf + α :=
  rfl

/-- Evaluation of `updateCoverFraction` when `found = false`. -/
@[simp]
theorem updateCoverFraction_false (α cf : ℝ) :
    updateCoverFraction α cf false = (1 - α) * cf :=
  rfl

/-- One call to `updateCoverFraction α cf found` equals one step of `cfEstimator α cf` with
binary indicator `if found then 1 else 0`. -/
theorem updateCoverFraction_eq_cfEstimator (α cf : ℝ) (found : Bool) :
    updateCoverFraction α cf found =
      cfEstimator α cf (fun _ ↦ if found then 1 else 0) 1 := by
  cases found <;> simp [updateCoverFraction]

/-- Updating `cfEstimator α init ind t` via `updateCoverFraction` produces
`cfEstimator α init ind (t + 1)` whenever `ind (t + 1) = if found then 1 else 0`. -/
theorem updateCoverFraction_cfEstimator_succ {α init : ℝ} {ind : ℕ → ℝ} {t : ℕ} {found : Bool}
    (hind : ind (t + 1) = if found then 1 else 0) :
    updateCoverFraction α (cfEstimator α init ind t) found = cfEstimator α init ind (t + 1) := by
  rw [cfEstimator_succ, hind]
  cases found <;> simp [updateCoverFraction]

/-! ### Multi-Level Insertion Non-Vacuity Witnesses -/

/-- Candidate child `(0, 3)` at level `1` for the root of `witnessTree`. -/
def witnessTop : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]

/-- Inserting `witnessTop = (0, 3)` at level `1` under `witnessRoot = (0, 0)` satisfies all
admissibility hypotheses of `DampedCoverTree.CanInsertChild`. -/
theorem witnessTree_canInsertChild_top :
    witnessTree.CanInsertChild 0 witnessRoot witnessTop := by
  refine ⟨by simp [witnessTree_coverSet, witnessCoverSet_zero], ?_, ?_, trivial, ?_⟩
  · rw [witnessTree_coverSet, show (0 : ℕ) + 1 = 1 from rfl, witnessCoverSet_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [witnessTop, witnessLeft_def] at h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [witnessTop, witnessRight_def] at h1
  · change ‖witnessTop - witnessRoot‖ < levelRadius 4 0
    rw [levelRadius_zero, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [witnessTop, witnessRoot_def]; norm_num
  · intro u hu _
    have hr : levelRadius witnessTree.rootRadius 1 = 2 := by
      change levelRadius 4 1 = 2; rw [levelRadius_succ, levelRadius_zero]; norm_num
    rw [hr, ← sq_lt_sq₀ (by norm_num) (norm_nonneg _)]
    rw [witnessTree_coverSet, show (0 : ℕ) + 1 = 1 from rfl, witnessCoverSet_one] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [witnessTop, witnessLeft_def]
      norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [witnessTop, witnessRight_def]

/-- Inserting `witnessTop` into `witnessTree` yields a well-formed 5-node Damped Cover Tree. -/
theorem witnessTree_insertChildAt_top_isWellFormed :
    (witnessTree.insertChildAt 0 witnessRoot witnessTop).IsWellFormed :=
  DampedCoverTree.insertChildAt_isWellFormed witnessTree_isWellFormed 0 witnessRoot witnessTop

/-- Root-only (`maxLevel = 0`) well-formed Damped Cover Tree on `ℝ²` with root `0`, verifying that
insertion at level `0` is non-vacuous even when `children 0 0 = ∅`. -/
def rootOnlyTree : DampedCoverTree 2 where
  rootRadius := 4
  rootRadius_pos := by norm_num
  dampingThreshold := 1 / 8
  dampingThreshold_pos := by norm_num
  dampingThreshold_lt_one := by norm_num
  maxLevel := 0
  coverSet := fun | 0 => {0} | _ + 1 => ∅
  coverSet_root_card := Finset.card_singleton 0
  coverSet_eq_empty_of_gt := fun l hl ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩; rfl
  parent := fun _ _ ↦ 0

/-- `rootOnlyTree` satisfies all three DCT invariants (`IsWellFormed`). -/
theorem rootOnlyTree_isWellFormed : rootOnlyTree.IsWellFormed := by
  refine ⟨fun l q hq ↦ ?_, fun l p hp q hq hpq ↦ ?_, fun l p hp q hq _ ↦ ?_⟩
  · simp [rootOnlyTree] at hq
  · cases l <;> simp [rootOnlyTree] at hp hq; exact False.elim (hpq (hp.trans hq.symm))
  · cases l <;> simp [DampedCoverTree.children_def, rootOnlyTree] at hq ⊢

/-- Inserting `(!₂[1, 0])` under the root `0` of `rootOnlyTree` (despite `children 0 0 = ∅`)
satisfies `CanInsertChild`. -/
theorem rootOnlyTree_canInsertChild :
    rootOnlyTree.CanInsertChild 0 0 (!₂[1, 0]) := by
  refine ⟨by simp [rootOnlyTree], by simp [rootOnlyTree], ?_, trivial, fun u hu _ ↦ by
    simp [rootOnlyTree] at hu⟩
  change ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ < levelRadius 4 0
  rw [levelRadius_zero, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Inserting `(!₂[1, 0])` into `rootOnlyTree` grows `maxLevel` from `0` to `1` and preserves
`IsWellFormed`. -/
theorem rootOnlyTree_insertChildAt_maxLevel :
    (rootOnlyTree.insertChildAt 0 0 (!₂[1, 0])).maxLevel = 1 ∧
      (!₂[1, 0]) ∈ (rootOnlyTree.insertChildAt 0 0 (!₂[1, 0])).children 0 0 :=
  ⟨DampedCoverTree.insertChildAt_maxLevel_succ_of_canInsertChild rootOnlyTree_canInsertChild,
    DampedCoverTree.mem_children_insertChildAt_of_canInsertChild rootOnlyTree_canInsertChild⟩

/-- Inserting `(!₂[1, 0])` into `rootOnlyTree` preserves well-formedness. -/
theorem rootOnlyTree_insertChildAt_isWellFormed :
    (rootOnlyTree.insertChildAt 0 0 (!₂[1, 0])).IsWellFormed :=
  DampedCoverTree.insertChildAt_isWellFormed rootOnlyTree_isWellFormed 0 0 (!₂[1, 0])

/-- Inserting `(!₂[2, 1])` under leaf `witnessRight = (2, 0)` at level `1` of `witnessTree`
satisfies `CanInsertChild` via root parent damping (`witnessTree.children 1 witnessRight = ∅`).
-/
theorem witnessTree_canInsertChild_right :
    witnessTree.CanInsertChild 1 witnessRight (!₂[2, 1]) := by
  refine ⟨by simp [witnessTree_coverSet, witnessCoverSet_one], ?_, ?_, ?_, ?_⟩
  · rw [witnessTree_coverSet, show (1 : ℕ) + 1 = 2 from rfl, witnessCoverSet_two]
    simp only [Finset.mem_singleton]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [witnessGrandchild_def] at h0; norm_num at h0
  · change ‖(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) - witnessRight‖ < levelRadius 4 1
    have hr : levelRadius 4 1 = 2 := by rw [levelRadius_succ, levelRadius_zero]; norm_num
    rw [hr, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [witnessRight_def]
  · change witnessTree.dampingThreshold ≤
      witnessTree.nodeCoveringFraction 0 (witnessTree.parent 0 witnessRight)
    have hp : witnessTree.parent 0 witnessRight = witnessRoot := rfl
    have hth : witnessTree.dampingThreshold = 1 / 8 := rfl
    rw [hp]; linarith [witnessTree_nodeCoveringFraction_root_ge_quarter]
  · intro u hu _
    rw [witnessTree_coverSet, show (1 : ℕ) + 1 = 2 from rfl, witnessCoverSet_two] at hu
    simp only [Finset.mem_singleton] at hu; subst hu
    have hr : levelRadius witnessTree.rootRadius 2 = 1 := by
      change levelRadius 4 2 = 1
      rw [levelRadius_succ, levelRadius_succ, levelRadius_zero]
      norm_num
    rw [hr, ← sq_lt_sq₀ zero_le_one (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [witnessGrandchild_def]; norm_num

/-- Inserting `(!₂[2, 1])` under `witnessRight` preserves `IsWellFormed`. -/
theorem witnessTree_insertChildAt_right_isWellFormed :
    (witnessTree.insertChildAt 1 witnessRight (!₂[2, 1])).IsWellFormed :=
  DampedCoverTree.insertChildAt_isWellFormed witnessTree_isWellFormed 1 witnessRight (!₂[2, 1])

/-- Starting top-down descent `insertDescend` at `witnessRoot` (`l = 0`) descends to leaf
`witnessRight` (`l = 1`) and inserts `(!₂[2, 1])` into `children 1 witnessRight`. -/
theorem witnessTree_insertDescend_right :
    witnessTree.insertDescend 0 witnessRoot (!₂[2, 1]) =
        witnessTree.insertChildAt 1 witnessRight (!₂[2, 1]) ∧
      (!₂[2, 1]) ∈
        (witnessTree.insertDescend 0 witnessRoot (!₂[2, 1])).children 1 witnessRight := by
  have hc : witnessRight ∈ witnessTree.children 0 witnessRoot := by
    simp [DampedCoverTree.children_def, witnessTree_coverSet, witnessCoverSet_one,
      witnessTree_parent, witnessParent_zero]
  have hdist : ‖(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) - witnessRight‖ <
      levelRadius witnessTree.rootRadius 1 := by
    have hr : levelRadius witnessTree.rootRadius 1 = 2 := by
      change levelRadius 4 1 = 2; rw [levelRadius_succ, levelRadius_zero]; norm_num
    rw [hr, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [witnessRight_def]
  have huniq : ∀ c' ∈ witnessTree.children 0 witnessRoot,
      ‖(!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) - c'‖ <
        levelRadius witnessTree.rootRadius 1 → c' = witnessRight := by
    intro c' hc' hlt
    rw [DampedCoverTree.mem_children_iff, witnessTree_coverSet, show (0 : ℕ) + 1 = 1 from rfl,
      witnessCoverSet_one] at hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc'.1 with rfl | rfl
    · have hr : levelRadius witnessTree.rootRadius 1 = 2 := by
        change levelRadius 4 1 = 2; rw [levelRadius_succ, levelRadius_zero]; norm_num
      rw [hr, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hlt
      simp [witnessLeft_def] at hlt; norm_num at hlt
    · rfl
  have hemp : witnessTree.children 1 witnessRight = ∅ := by
    have hne : witnessLeft ≠ witnessRight := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [witnessLeft_def, witnessRight_def] at h0; norm_num at h0
    ext x
    simp [DampedCoverTree.children_def, witnessTree_coverSet, witnessCoverSet_two,
      witnessTree_parent, witnessParent_one, hne]
  have heq := DampedCoverTree.insertDescend_eq_insertChildAt_succ hc hdist huniq hemp
  exact ⟨heq, heq ▸ DampedCoverTree.mem_children_insertChildAt_of_canInsertChild
    witnessTree_canInsertChild_right⟩

/-- Inserting `(!₂[-1, 3 / 2])` under deepest leaf `witnessGrandchild` (`l = 2 = maxLevel`)
satisfies `CanInsertChild` via level-1 parent `witnessLeft`'s covering fraction. -/
theorem witnessTree_canInsertChild_grandchild :
    witnessTree.CanInsertChild 2 witnessGrandchild (!₂[-1, 3 / 2]) := by
  have hleft_cf : (1 / 4 : ℝ) ≤ witnessTree.nodeCoveringFraction 1 witnessLeft := by
    have hmem : witnessGrandchild ∈ witnessTree.children 1 witnessLeft := by
      simp [DampedCoverTree.children_def, witnessTree_coverSet, witnessCoverSet_two,
        witnessTree_parent, witnessParent_one]
    have hsub : Metric.ball witnessGrandchild (levelRadius 4 1 / 2) ⊆
        Metric.ball witnessLeft (levelRadius 4 1) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hr : levelRadius 4 1 = 2 := by rw [levelRadius_succ, levelRadius_zero]; norm_num
      have hlg : ‖witnessGrandchild - witnessLeft‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]; simp [witnessGrandchild_def, witnessLeft_def]
      rw [hr] at hy ⊢
      calc ‖y - witnessLeft‖ = ‖(y - witnessGrandchild) + (witnessGrandchild - witnessLeft)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖y - witnessGrandchild‖ + ‖witnessGrandchild - witnessLeft‖ := norm_add_le _ _
        _ < 2 / 2 + 1 := add_lt_add_of_lt_of_le hy hlg.le
        _ = 2 := by norm_num
    calc (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
      _ ≤ witnessTree.nodeCoveringFraction 1 witnessLeft :=
        coveringFraction_ge_two_pow_neg_of_ball_subset
          (levelRadius_pos witnessTree.rootRadius_pos 1) hmem hsub
  refine ⟨by simp [witnessTree_coverSet, witnessCoverSet_two],
    by simp [witnessTree_coverSet, witnessCoverSet_add_three],
    ?_, ?_, fun u hu _ ↦ by simp [witnessTree_coverSet, witnessCoverSet_add_three] at hu⟩
  · change ‖(!₂[-1, 3 / 2] : EuclideanSpace ℝ (Fin 2)) - witnessGrandchild‖ < levelRadius 4 2
    have hr : levelRadius 4 2 = 1 := by
      rw [levelRadius_succ, levelRadius_succ, levelRadius_zero]; norm_num
    rw [hr, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [witnessGrandchild_def]; norm_num
  · change witnessTree.dampingThreshold ≤
      witnessTree.nodeCoveringFraction 1 (witnessTree.parent 1 witnessGrandchild)
    have hp : witnessTree.parent 1 witnessGrandchild = witnessLeft := rfl
    have hth : witnessTree.dampingThreshold = 1 / 8 := rfl
    rw [hp]; linarith

/-- Inserting `(!₂[-1, 3 / 2])` under `witnessGrandchild` grows `maxLevel` from `2` to `3`. -/
theorem witnessTree_insertChildAt_grandchild_maxLevel :
    (witnessTree.insertChildAt 2 witnessGrandchild (!₂[-1, 3 / 2])).maxLevel = 3 ∧
      (witnessTree.insertChildAt 2 witnessGrandchild (!₂[-1, 3 / 2])).IsWellFormed :=
  ⟨DampedCoverTree.insertChildAt_maxLevel_succ_of_canInsertChild
      witnessTree_canInsertChild_grandchild,
    DampedCoverTree.insertChildAt_isWellFormed witnessTree_isWellFormed 2
      witnessGrandchild (!₂[-1, 3 / 2])⟩

end

end Papers.arxiv_2108_10411

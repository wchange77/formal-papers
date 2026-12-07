module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Zunker, Marvin Geiselhart, Lucas
   Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn, "Row-Merged Polar Codes:
   Analysis, Design and Decoder Implementation", arXiv:2312.14749 (v1),
   https://arxiv.org/abs/2312.14749v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14749.RowMergeDesign

import Mathlib.Tactic.FinCases

/-!
# Computable Row-Merge Evaluation, Literal-Criterion Counterexample, and Window Equivalence

This module provides decidable list-based evaluation mirrors for the greedy row-merge selection
algorithms of Section III-B (`sec_design.tex`) and proves concrete $[16, 2]_2$ witnesses for
`arXiv:2312.14749v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_14749.popcountBounded`,
  `Papers.arxiv_2312_14749.popcount_eq_popcountBounded`,
  `Papers.arxiv_2312_14749.ldiffPopcountBounded`,
  `Papers.arxiv_2312_14749.popcount_ldiff_eq_ldiffPopcountBounded`:
  bounded `testBit` evaluations of binary weight and bitwise-difference weight.
* `Papers.arxiv_2312_14749.rowMergedMinDistList`,
  `Papers.arxiv_2312_14749.rowMergedMinDist_eq_rowMergedMinDistList`,
  `Papers.arxiv_2312_14749.rowMergedMinWeightCountList`,
  `Papers.arxiv_2312_14749.rowMergedMinWeightCount_eq_rowMergedMinWeightCountList`,
  `Papers.arxiv_2312_14749.minRowWeightList`,
  `Papers.arxiv_2312_14749.minRowWeight_eq_minRowWeightList`,
  `Papers.arxiv_2312_14749.minWeightIndicesList`,
  `Papers.arxiv_2312_14749.mergeRowsWindowedList`,
  `Papers.arxiv_2312_14749.toFinset_mergeRowsWindowedList`:
  pure list evaluation mirrors for `rowMergedMinDist`, `rowMergedMinWeightCount`, `minRowWeight`,
  `minWeightIndices`, and `mergeRowsWindowed`, together with exact soundness proofs.
* `Papers.arxiv_2312_14749.plain_spectrum_four_three_fifteen`,
  `Papers.arxiv_2312_14749.merged_spectrum_four_three_fifteen_fourteen`,
  `Papers.arxiv_2312_14749.erratum2_literalMergeRows_rejects_distance_increase`,
  `Papers.arxiv_2312_14749.mergeRowsTwo_eq_mergeRows_four_three_fifteen`:
  exact $[16, 2]_2$ spectrum evaluations, counterexample to the literal outer acceptance check
  $A_{d_{\min}}^* < A_{d_{\min}}^{**}$, and equivalence of the two-index simplification with full
  row-merge search on $\mathcal{I} = \{3, 15\}$.

## Source correspondence

* `sec_design.tex`: lines 83–138 (Alg. `alg:row_merge`,
  Rem. `rk:simplification`)

## Formalization Notes

* `sec_design.tex:111`: the outer acceptance check of Alg. `alg:row_merge` writes
  $A_{d_{\min}}^* < A_{d_{\min}}^{**}$, omitting the strict distance-improvement case
  $d_{\min}^* > d_{\min}^{**}$. `erratum2_literalMergeRows_rejects_distance_increase` proves on
  $n = 4$, $\mathcal{I} = \{3, 15\}$ that `literalMergeRows` returns $\emptyset$ with $d_{\min} = 4$
  because $A_8 = 2 \not< 1 = A_4$, whereas repaired `mergeRows` returns $\{(3, 13)\}$ with
  $d_{\min} = 8$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators

private theorem zmod_two_eq_zero_or_one'' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private theorem card_frozenSet_sdiff_insert_lt_eval {n : ℕ} {I D : Finset (Fin (2 ^ n))}
    {f : Fin (2 ^ n)} (hfI : f ∉ I) (hfD : f ∉ D) :
    (frozenSet I \ insert f D).card < (frozenSet I \ D).card := by
  have heq : frozenSet I \ insert f D = (frozenSet I \ D).erase f := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨mem_frozenSet.mpr hfI, hfD⟩)

/-! ### Bounded `testBit` and Pure `List` Evaluation Mirrors -/

/-- Bounded binary Hamming weight $\sum_{k=0}^{n-1} x_{(k)}$ evaluated over `List.range n`. -/
@[expose] def popcountBounded (n x : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ x.testBit k).length

private theorem sum_range_ite_eq_length_filter (m : ℕ) (p : ℕ → Bool) :
    (∑ l ∈ Finset.range m, if p l then 1 else 0) =
      ((List.range m).filter fun l ↦ p l).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
    cases hpm : p m <;> simp [hpm]

/-- For every $i \in \mathrm{Fin}(2^n)$, `Nat.popcount` agrees with `popcountBounded n i.1`. -/
theorem popcount_eq_popcountBounded {n : ℕ} (i : Fin (2 ^ n)) :
    i.1.popcount = popcountBounded n i.1 := by
  rw [popcount_eq_sum_testBit_range i, popcountBounded, sum_range_ite_eq_length_filter]

/-- Bounded bitwise-difference Hamming weight $\lvert \mathrm{supp}(a) \setminus \mathrm{supp}(b)
\rvert$ over the lowest $n$ bits. -/
@[expose] def ldiffPopcountBounded (n a b : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ a.testBit k && !b.testBit k).length

/-- For $f \in \mathrm{Fin}(2^n)$ and any $i \in \mathbb{N}$, `(Nat.ldiff f.1 i).popcount` equals
`ldiffPopcountBounded n f.1 i`. -/
theorem popcount_ldiff_eq_ldiffPopcountBounded {n : ℕ} (f : Fin (2 ^ n)) (i : ℕ) :
    (Nat.ldiff f.1 i).popcount = ldiffPopcountBounded n f.1 i := by
  have hsub : Finset.equivBitIndices (Nat.ldiff f.1 i) ⊆ Finset.equivBitIndices f.1 := by
    rw [Finset.equivBitIndices_ldiff]; exact Finset.sdiff_subset
  have hle : Nat.ldiff f.1 i ≤ f.1 := by
    conv_lhs => rw [← Finset.equivBitIndices.symm_apply_apply (Nat.ldiff f.1 i)]
    conv_rhs => rw [← Finset.equivBitIndices.symm_apply_apply f.1]
    exact Finset.sum_le_sum_of_subset hsub
  have hpop := popcount_eq_sum_testBit_range (⟨Nat.ldiff f.1 i, hle.trans_lt f.2⟩ : Fin (2 ^ n))
  dsimp only at hpop
  rw [hpop, ldiffPopcountBounded, ← sum_range_ite_eq_length_filter]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Nat.testBit_ldiff]

private theorem pairwise_lt_finRange (m : ℕ) : (List.finRange m).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hab ↦ by simp [hab]

private theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => (List.not_mem_nil ((hmem b).mpr List.mem_cons_self)).elim
  | a :: _, [], _, _, hmem => (List.not_mem_nil ((hmem a).mp List.mem_cons_self)).elim
  | a :: as, b :: bs, h₁, h₂, hmem => by
    obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with h | habs
      · exact h
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with h | hbas
        · exact h.symm
        · exact (lt_asymm (hb_lt a habs) (ha_lt b hbas)).elim
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff has hbs fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (ha_lt x hx).ne'
    · exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (hb_lt x hx).ne'

/-- Computable bit-domination check for row $i$ and column $j$ of $G_{2^n}$. -/
@[expose] def polarBitBounded (n i j : ℕ) : Bool :=
  (List.range n).all fun k ↦ !j.testBit k || i.testBit k

/-- Boolean-to-$\mathbb{F}_2$ conversion. -/
@[expose] def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_bne (b₁ b₂ : Bool) : b2z (b₁ != b₂) = b2z b₁ + b2z b₂ := by
  cases b₁ <;> cases b₂ <;> decide

private theorem b2z_ne_zero_iff (b : Bool) : b2z b ≠ 0 ↔ b = true := by
  cases b <;> decide

private theorem polarTransformMatrix_eq_b2z_polarBitBounded {n : ℕ} (i j : Fin (2 ^ n)) :
    polarTransformMatrix n i j = b2z (polarBitBounded n i.1 j.1) := by
  by_cases hb : polarBitBounded n i.1 j.1 = true
  · simp only [hb, b2z, ↓reduceIte]
    rw [polarTransformMatrix_eq_one_iff_testBit]
    intro k hk
    have hkn : k < n := by
      by_contra hge
      have hlt : j.1 < 2 ^ k := j.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hk
      exact Bool.false_ne_true hk
    simpa [hk] using List.all_eq_true.mp hb k (List.mem_range.mpr hkn)
  · have hbf : polarBitBounded n i.1 j.1 = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, b2z, Bool.false_eq_true, ↓reduceIte]
    rcases zmod_two_eq_zero_or_one'' (polarTransformMatrix n i j) with h0 | h1
    · exact h0
    · exfalso; rw [polarTransformMatrix_eq_one_iff_testBit] at h1; apply hb
      rw [polarBitBounded, List.all_eq_true]
      intro k _; cases hjk : j.1.testBit k <;> simp [h1, hjk]

private theorem b2z_foldl_bne {α : Type*} (L : List α) (p : α → Bool) (init : Bool) :
    b2z (L.foldl (fun acc x ↦ acc != p x) init) =
      b2z init + (L.map fun x ↦ b2z (p x)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, b2z_bne, add_assoc]

private theorem b2z_foldl_bne_eq_sum_toFinset {α : Type*} [DecidableEq α]
    {L : List α} (hL : L.Nodup) (p : α → Bool) :
    b2z (L.foldl (fun acc x ↦ acc != p x) false) = ∑ x ∈ L.toFinset, b2z (p x) := by
  rw [b2z_foldl_bne, List.sum_toFinset _ hL]; simp [b2z]

/-- Entry $(i, d)$ of the list-represented row-merge matrix over $\mathbb{F}_2$. -/
@[expose] def rowMergeEntryBool {n : ℕ} (IL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) (i d : Fin (2 ^ n)) : Bool :=
  (IL.contains i && (i == d)) || RL.contains (i, d)

private theorem b2z_rowMergeEntryBool {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} {RL : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hIL : IL.toFinset = I) (hRL : RL.toFinset = R) (i d : Fin (2 ^ n)) :
    b2z (rowMergeEntryBool IL RL i d) = rowMergeMatrix I R i d := by
  have hcond :
      rowMergeEntryBool IL RL i d = true ↔ ((i ∈ I ∧ i = d) ∨ (i, d) ∈ R) := by
    simp [rowMergeEntryBool, ← hIL, ← hRL]
  rw [rowMergeMatrix_apply, b2z]
  by_cases h1 : rowMergeEntryBool IL RL i d = true
  · have h2 : (i ∈ I ∧ i = d) ∨ (i, d) ∈ R := hcond.mp h1
    simp [h1, h2]
  · have h2 : ¬ ((i ∈ I ∧ i = d) ∨ (i, d) ∈ R) := fun h ↦ h1 (hcond.mpr h)
    simp [h1, h2]

/-- Pre-transformed bit $u_d$ induced by message support list `SL` under row-merges `RL`. -/
@[expose] def subsetPreTransformBool {n : ℕ} (IL SL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) (d : Fin (2 ^ n)) : Bool :=
  SL.foldl (fun acc i ↦ acc != rowMergeEntryBool IL RL i d) false

/-- List of active coordinates $d$ with $u_d = 1$ induced by message support `SL`. -/
@[expose] def activeCoordsList (n : ℕ) (IL SL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter (subsetPreTransformBool IL SL RL)

/-- Coordinate $j$ of the polar codeword generated by active row set `activeD`. -/
@[expose] def subsetCodewordBool (n : ℕ) (activeD : List (Fin (2 ^ n)))
    (j : Fin (2 ^ n)) : Bool :=
  activeD.foldl (fun acc d ↦ acc != polarBitBounded n d.1 j.1) false

/-- Hamming weight of the codeword generated by message support list `SL` and merges `RL`. -/
@[expose] def subsetCodewordWeightList (n : ℕ) (IL SL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) : ℕ :=
  let activeD := activeCoordsList n IL SL RL
  ((List.finRange (2 ^ n)).filter (subsetCodewordBool n activeD)).length

private def listToMessage {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (SL : List (Fin (2 ^ n))) : I → ZMod 2 :=
  fun r ↦ if r.1 ∈ SL then 1 else 0

private def messageToList {n : ℕ} {I : Finset (Fin (2 ^ n))}
    (IL : List (Fin (2 ^ n))) (m : I → ZMod 2) : List (Fin (2 ^ n)) :=
  IL.filter fun i ↦ rateProfileVec I m i == 1

private theorem listToMessage_messageToList {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) (m : I → ZMod 2) :
    listToMessage I (messageToList IL m) = m := by
  ext ⟨i, hi⟩
  have hiIL : i ∈ IL := List.mem_toFinset.mp (hIL.symm ▸ hi)
  simp only [listToMessage, messageToList, List.mem_filter, hiIL, true_and,
    rateProfileVec_apply_mem I m hi, beq_iff_eq]
  rcases zmod_two_eq_zero_or_one'' (m ⟨i, hi⟩) with h | h <;> simp [h]

private theorem messageToList_listToMessage {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {IL SL : List (Fin (2 ^ n))} (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I)
    (hSL : SL ∈ IL.sublists) :
    messageToList IL (listToMessage I SL) = SL := by
  have hsub : SL.Sublist IL := List.mem_sublists.mp hSL
  refine eq_of_pairwise_lt_of_mem_iff (hPair.filter _) (hPair.sublist hsub) fun i ↦ ?_
  simp only [messageToList, List.mem_filter, beq_iff_eq]
  refine ⟨fun ⟨hiIL, hval⟩ ↦ ?_, fun hiSL ↦ ?_⟩
  · have hiI : i ∈ I := hIL ▸ List.mem_toFinset.mpr hiIL
    rw [rateProfileVec_apply_mem I _ hiI] at hval
    by_cases hiSL : i ∈ SL <;> simp [listToMessage, hiSL] at hval ⊢
  · have hiIL : i ∈ IL := hsub.subset hiSL
    have hiI : i ∈ I := hIL ▸ List.mem_toFinset.mpr hiIL
    exact ⟨hiIL, by simp [rateProfileVec_apply_mem I _ hiI, listToMessage, hiSL]⟩

private theorem subsetCodewordWeightList_eq_hammingNorm {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {IL SL : List (Fin (2 ^ n))} {RL : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) (hRL : RL.toFinset = R)
    (hSL : SL ∈ IL.sublists) :
    subsetCodewordWeightList n IL SL RL =
      hammingNorm (ptpcPreTransform I (rowMergeMatrix I R) (listToMessage I SL) ᵥ*
        polarTransformMatrix n) := by
  have hsub : SL.Sublist IL := List.mem_sublists.mp hSL
  have hSL_nd : SL.Nodup := (hPair.sublist hsub).imp ne_of_lt
  have hSL_subI : SL.toFinset ⊆ I := fun i hi ↦
    hIL ▸ List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hi))
  have hu : ∀ d : Fin (2 ^ n),
      b2z (subsetPreTransformBool IL SL RL d) =
        ptpcPreTransform I (rowMergeMatrix I R) (listToMessage I SL) d := by
    intro d
    rw [subsetPreTransformBool, b2z_foldl_bne_eq_sum_toFinset hSL_nd, ptpcPreTransform_apply]
    have hv : ∀ i : Fin (2 ^ n),
        rateProfileVec I (listToMessage I SL) i = if i ∈ SL.toFinset then 1 else 0 := by
      intro i
      by_cases hiI : i ∈ I
      · simp [listToMessage, hiI]
      · have hiS : i ∉ SL.toFinset := fun hs ↦ hiI (hSL_subI hs)
        simp [hiI, hiS]
    calc
      ∑ i ∈ SL.toFinset, b2z (rowMergeEntryBool IL RL i d)
        = ∑ i ∈ SL.toFinset, rowMergeMatrix I R i d :=
          Finset.sum_congr rfl fun i _ ↦ b2z_rowMergeEntryBool hIL hRL i d
      _ = ∑ i : Fin (2 ^ n),
            (if i ∈ SL.toFinset then (1 : ZMod 2) else 0) * rowMergeMatrix I R i d := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ SL.toFinset) fun i _ hiS ↦ by simp [hiS]]
          exact Finset.sum_congr rfl fun i hiS ↦ by simp [hiS]
      _ = ∑ i : Fin (2 ^ n),
            rateProfileVec I (listToMessage I SL) i * rowMergeMatrix I R i d :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
  let activeD := activeCoordsList n IL SL RL
  have hactive_nd : activeD.Nodup := (List.nodup_finRange (2 ^ n)).filter _
  have hactive_fin :
      activeD.toFinset =
        Finset.univ.filter fun d ↦ subsetPreTransformBool IL SL RL d = true := by
    ext d; simp [activeD, activeCoordsList]
  have hc : ∀ j : Fin (2 ^ n),
      b2z (subsetCodewordBool n activeD j) =
        (ptpcPreTransform I (rowMergeMatrix I R) (listToMessage I SL) ᵥ*
          polarTransformMatrix n) j := by
    intro j
    rw [subsetCodewordBool, b2z_foldl_bne_eq_sum_toFinset hactive_nd, hactive_fin]
    simp only [vecMul, dotProduct]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← hu d, polarTransformMatrix_eq_b2z_polarBitBounded d j]
    cases subsetPreTransformBool IL SL RL d <;> simp [b2z]
  have hfilt_nd :
      ((List.finRange (2 ^ n)).filter (subsetCodewordBool n activeD)).Nodup :=
    (List.nodup_finRange (2 ^ n)).filter _
  have hfilt_eq :
      ((List.finRange (2 ^ n)).filter (subsetCodewordBool n activeD)).toFinset =
        Finset.univ.filter fun j ↦
          (ptpcPreTransform I (rowMergeMatrix I R) (listToMessage I SL) ᵥ*
            polarTransformMatrix n) j ≠ 0 := by
    ext j; simp [← hc j, b2z_ne_zero_iff]
  change ((List.finRange (2 ^ n)).filter (subsetCodewordBool n activeD)).length =
    (Finset.univ.filter fun j ↦ _ ≠ 0).card
  rw [← hfilt_eq, List.toFinset_card_of_nodup hfilt_nd]

private theorem foldr_min_le_of_mem {α : Type*} (f : α → ℕ) (init : ℕ) :
    ∀ {M : List α} {y : α}, y ∈ M → (M.map f).foldr min init ≤ f y
  | [], _, hy => (List.not_mem_nil hy).elim
  | a :: as, y, hy => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hy with rfl | hyas
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (foldr_min_le_of_mem f init hyas)

private theorem le_foldr_min_of_forall {α : Type*} (f : α → ℕ) (init b : ℕ) (hb : b ≤ init) :
    ∀ {M : List α}, (∀ z ∈ M, b ≤ f z) → b ≤ (M.map f).foldr min init
  | [], _ => hb
  | a :: as, hM => by
    simp only [List.map_cons, List.foldr_cons]
    exact le_min (hM a List.mem_cons_self)
      (le_foldr_min_of_forall f init b hb fun z hz ↦ hM z (List.mem_cons_of_mem a hz))

private theorem foldr_min_eq_inf'_of_toFinset {α : Type*} [DecidableEq α]
    {L : List α} {T : Finset α} (hT : T.Nonempty) (hL : L.toFinset = T)
    (f : α → ℕ) (init : ℕ) (hinit : ∃ x ∈ T, f x ≤ init) :
    (L.map f).foldr min init = T.inf' hT f := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun y hy ↦
      foldr_min_le_of_mem f init (List.mem_toFinset.mp (hL.symm ▸ hy))
  · obtain ⟨x₀, hx₀, hx₀_le⟩ := hinit
    exact le_foldr_min_of_forall f init (T.inf' hT f) ((Finset.inf'_le f hx₀).trans hx₀_le)
      fun z hz ↦ Finset.inf'_le f (hL ▸ List.mem_toFinset.mpr hz)

/-- Pure list-based evaluation of the minimum distance $d_{\min}(\mathcal{P}(\mathcal{I},
\mathcal{R}))$ for a strictly sorted list `IL` representing $\mathcal{I}$ and merge list `RL`
representing $\mathcal{R}$. -/
@[expose] def rowMergedMinDistList (n : ℕ) (IL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) : ℕ :=
  match IL with
  | [] => 0
  | _ :: _ =>
    ((IL.sublists.filter fun SL ↦ !SL.isEmpty).map
      fun SL ↦ subsetCodewordWeightList n IL SL RL).foldr min (2 ^ n + 1)

/-- Agreement between `rowMergedMinDist` and `rowMergedMinDistList` on valid row-merges. -/
theorem rowMergedMinDist_eq_rowMergedMinDistList {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} {RL : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) (hRL : RL.toFinset = R)
    (hR : ValidRowMerges I R) :
    rowMergedMinDist n I R = rowMergedMinDistList n IL RL := by
  cases IL with
  | nil =>
    simp only [List.toFinset_nil] at hIL; subst hIL; simp [rowMergedMinDistList]
  | cons a as =>
    have haI : a ∈ I := hIL ▸ List.mem_toFinset.mpr List.mem_cons_self
    have hI : I.Nonempty := ⟨a, haI⟩
    have hT := isPreTransformMatrix_rowMergeMatrix hR
    rw [rowMergedMinDist_def, rowMergedPolarCode_def,
      hammingMinDist_ptpcCode_eq_inf'_messages hT hI]
    dsimp only [rowMergedMinDistList]
    let neSublists := (a :: as).sublists.filter fun SL ↦ !SL.isEmpty
    have htoFin :
        (neSublists.map (listToMessage I)).toFinset = Finset.univ.erase (0 : I → ZMod 2) := by
      ext m
      simp only [neSublists, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨SL, ⟨hSL, hne⟩, rfl⟩
        intro h0
        have hnil : SL = [] := by
          rw [← messageToList_listToMessage hPair hIL hSL, h0]
          simp [messageToList]
        subst hnil; simp at hne
      · intro hm0
        refine ⟨messageToList (a :: as) m, ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩,
          listToMessage_messageToList hIL m⟩
        cases hml : messageToList (a :: as) m with
        | nil =>
          exfalso; apply hm0
          rw [← listToMessage_messageToList hIL m, hml]
          ext r; simp [listToMessage]
        | cons _ _ => simp
    let mOne : I → ZMod 2 := fun _ ↦ 1
    have hmOne_ne : mOne ≠ 0 := fun h0 ↦ by simpa [mOne] using congrFun h0 ⟨a, haI⟩
    have hmOne_mem : mOne ∈ Finset.univ.erase (0 : I → ZMod 2) :=
      Finset.mem_erase.mpr ⟨hmOne_ne, Finset.mem_univ _⟩
    let wMsg : (I → ZMod 2) → ℕ := fun m ↦
      hammingNorm (ptpcPreTransform I (rowMergeMatrix I R) m ᵥ* polarTransformMatrix n)
    have hmap_eq :
        (neSublists.map fun SL ↦ subsetCodewordWeightList n (a :: as) SL RL) =
          (neSublists.map (listToMessage I)).map wMsg := by
      rw [List.map_map]
      exact List.map_congr_left fun SL hSL ↦
        subsetCodewordWeightList_eq_hammingNorm hPair hIL hRL (List.mem_filter.mp hSL).1
    have hbound : wMsg mOne ≤ 2 ^ n + 1 := by
      have hle : wMsg mOne ≤ 2 ^ n := (Finset.card_le_univ _).trans (by simp)
      omega
    rw [hmap_eq, foldr_min_eq_inf'_of_toFinset ⟨mOne, hmOne_mem⟩ htoFin wMsg (2 ^ n + 1)
      ⟨mOne, hmOne_mem, hbound⟩]

/-- Pure list-based evaluation of $A_{d_{\min}}(\mathcal{P}(\mathcal{I}, \mathcal{R}))$. -/
@[expose] def rowMergedMinWeightCountList (n : ℕ) (IL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n))) : ℕ :=
  let d := rowMergedMinDistList n IL RL
  (IL.sublists.filter fun SL ↦ subsetCodewordWeightList n IL SL RL == d).length

/-- Agreement between `rowMergedMinWeightCount` and `rowMergedMinWeightCountList` on valid
row-merges. -/
theorem rowMergedMinWeightCount_eq_rowMergedMinWeightCountList {n : ℕ}
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} {RL : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) (hRL : RL.toFinset = R)
    (hR : ValidRowMerges I R) :
    rowMergedMinWeightCount n I R = rowMergedMinWeightCountList n IL RL := by
  have hT := isPreTransformMatrix_rowMergeMatrix hR
  rw [rowMergedMinWeightCount_def, rowMergedMinDist_eq_rowMergedMinDistList hPair hIL hRL hR,
    rowMergedPolarCode_def, weightDistribution_ptpcCode_eq_card_messages hT,
    rowMergedMinWeightCountList]
  let d := rowMergedMinDistList n IL RL
  let wMsg : (I → ZMod 2) → ℕ := fun m ↦
    hammingNorm (ptpcPreTransform I (rowMergeMatrix I R) m ᵥ* polarTransformMatrix n)
  let M := IL.sublists.map (listToMessage I)
  have hIL_nd : IL.Nodup := List.nodup_iff_pairwise_ne.mpr (hPair.imp ne_of_lt)
  have hM_nd : M.Nodup := by
    rw [List.nodup_map_iff_inj_on hIL_nd.sublists]
    intro SL₁ h₁ SL₂ h₂ heq
    rw [← messageToList_listToMessage hPair hIL h₁,
      ← messageToList_listToMessage hPair hIL h₂, heq]
  have hM_fin : M.toFinset = Finset.univ := by
    ext m
    simp only [M, List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
    exact ⟨messageToList IL m, List.mem_sublists.mpr List.filter_sublist,
      listToMessage_messageToList hIL m⟩
  have hM_filt_nd : (M.filter fun m ↦ wMsg m == d).Nodup := hM_nd.filter _
  have hM_filt_fin :
      (M.filter fun m ↦ wMsg m == d).toFinset = Finset.univ.filter fun m ↦ wMsg m = d := by
    ext m; simp [← hM_fin]
  change (Finset.univ.filter fun m ↦ wMsg m = d).card = _
  rw [← hM_filt_fin, List.toFinset_card_of_nodup hM_filt_nd]
  simp only [M, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun SL hSL ↦ ?_
  dsimp only [Function.comp_apply, wMsg]
  rw [subsetCodewordWeightList_eq_hammingNorm hPair hIL hRL hSL]

/-- Pure list-based evaluation of the plain polar minimum row weight $w_{\min}(\mathcal{I})$. -/
@[expose] def minRowWeightList (n : ℕ) (IL : List (Fin (2 ^ n))) : ℕ :=
  match IL with
  | [] => 0
  | _ :: _ => (IL.map fun i ↦ 2 ^ popcountBounded n i.1).foldr min (2 ^ n + 1)

/-- Agreement between `minRowWeight` and `minRowWeightList`. -/
theorem minRowWeight_eq_minRowWeightList {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) :
    minRowWeight n I = minRowWeightList n IL := by
  cases IL with
  | nil =>
    simp only [List.toFinset_nil] at hIL; subst hIL; simp [minRowWeightList]
  | cons a as =>
    have haI : a ∈ I := hIL ▸ List.mem_toFinset.mpr List.mem_cons_self
    have hI : I.Nonempty := ⟨a, haI⟩
    have hpop_le : popcountBounded n a.1 ≤ n := (List.length_filter_le _ _).trans (by simp)
    have hpow_le : 2 ^ popcountBounded n a.1 ≤ 2 ^ n + 1 :=
      (Nat.pow_le_pow_right (by omega) hpop_le).trans (by omega)
    dsimp only [minRowWeightList]
    rw [foldr_min_eq_inf'_of_toFinset hI hIL _ (2 ^ n + 1) ⟨a, haI, hpow_le⟩,
      minRowWeight_eq_inf' hI]
    exact Finset.inf'_congr hI rfl fun i _ ↦ congrArg (2 ^ ·) (popcount_eq_popcountBounded i)

private theorem sort_eq_of_pairwise_lt {α : Type*} [LinearOrder α] {L : List α} {S : Finset α}
    (hPair : L.Pairwise (· < ·)) (hS : L.toFinset = S) :
    S.sort (· ≤ ·) = L :=
  eq_of_pairwise_lt_of_mem_iff (Finset.sortedLT_sort S).pairwise hPair fun x ↦ by
    rw [Finset.mem_sort, ← hS, List.mem_toFinset]

private theorem smallestIndices_eq_take_of_pairwise_lt {α : Type*} [LinearOrder α] (k : ℕ)
    {L : List α} {S : Finset α} (hPair : L.Pairwise (· < ·)) (hS : L.toFinset = S) :
    smallestIndices k S = L.take k := by
  rw [smallestIndices_def, sort_eq_of_pairwise_lt hPair hS]

/-- Strictly sorted list of minimum-weight information indices $\mathcal{I}_{w_{\min}}$. -/
@[expose] def minWeightIndicesList (n : ℕ) (IL : List (Fin (2 ^ n))) : List (Fin (2 ^ n)) :=
  let wMin := minRowWeightList n IL
  (List.finRange (2 ^ n)).filter fun j ↦
    IL.contains j && decide (2 ^ popcountBounded n j.1 = wMin)

/-- `minWeightIndicesList` is strictly increasing. -/
theorem pairwise_lt_minWeightIndicesList (n : ℕ) (IL : List (Fin (2 ^ n))) :
    (minWeightIndicesList n IL).Pairwise (· < ·) :=
  (pairwise_lt_finRange (2 ^ n)).filter _

/-- `minWeightIndicesList` represents `minWeightIndices n I`. -/
theorem toFinset_minWeightIndicesList {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) :
    (minWeightIndicesList n IL).toFinset = minWeightIndices n I := by
  ext j
  simp [minWeightIndicesList, ← hIL, ← minRowWeight_eq_minRowWeightList hIL,
    ← popcount_eq_popcountBounded]

/-- Sorted list of weight-increasing unused subsequent frozen indices $\mathcal{F}_i^* \setminus
\mathcal{D}$. -/
@[expose] def weightIncreasingFrozenList (n : ℕ) (IL DL : List (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun f ↦
    !IL.contains f && decide (i < f) && decide (2 ≤ ldiffPopcountBounded n f.1 i.1) &&
      !DL.contains f

private theorem pairwise_lt_weightIncreasingFrozenList (n : ℕ) (IL DL : List (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) : (weightIncreasingFrozenList n IL DL i).Pairwise (· < ·) :=
  (pairwise_lt_finRange (2 ^ n)).filter _

private theorem toFinset_weightIncreasingFrozenList {n : ℕ} {I D : Finset (Fin (2 ^ n))}
    {IL DL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) (hDL : DL.toFinset = D)
    (i : Fin (2 ^ n)) :
    (weightIncreasingFrozenList n IL DL i).toFinset = weightIncreasingFrozen n I i \ D := by
  ext f
  rw [Finset.mem_sdiff, mem_weightIncreasingFrozen_iff_ldiff,
    popcount_ldiff_eq_ldiffPopcountBounded]
  simp [weightIncreasingFrozenList, ← hIL, ← hDL, and_assoc]

/-- Sorted list of all unused subsequent frozen indices $\{f \in \mathcal{F} \mid i < f\}
\setminus \mathcal{D}$. -/
@[expose] def subsequentFrozenList (n : ℕ) (IL DL : List (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun f ↦
    !IL.contains f && decide (i < f) && !DL.contains f

private theorem pairwise_lt_subsequentFrozenList (n : ℕ) (IL DL : List (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) : (subsequentFrozenList n IL DL i).Pairwise (· < ·) :=
  (pairwise_lt_finRange (2 ^ n)).filter _

private theorem toFinset_subsequentFrozenList {n : ℕ} {I D : Finset (Fin (2 ^ n))}
    {IL DL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) (hDL : DL.toFinset = D)
    (i : Fin (2 ^ n)) :
    (subsequentFrozenList n IL DL i).toFinset =
      (weightIncreasingFrozen n I i ∪ weightNonIncreasingFrozen n I i) \ D := by
  rw [weightIncreasingFrozen_union_weightNonIncreasingFrozen]
  ext f; simp [subsequentFrozenList, mem_frozenSet, ← hIL, ← hDL, and_assoc]

/-- Windowed list of candidate dynamic-frozen targets for index $i$. -/
@[expose] def mergeCandidateFrozenList (increaseWeight : Bool) (window n : ℕ)
    (IL DL : List (Fin (2 ^ n))) (i : Fin (2 ^ n)) : List (Fin (2 ^ n)) :=
  if increaseWeight then
    (weightIncreasingFrozenList n IL DL i).take window
  else
    (subsequentFrozenList n IL DL i).take window

private theorem mergeCandidateFrozen_eq_list (increaseWeight : Bool) (window n : ℕ)
    {I D : Finset (Fin (2 ^ n))} {IL DL : List (Fin (2 ^ n))}
    (hIL : IL.toFinset = I) (hDL : DL.toFinset = D) (i : Fin (2 ^ n)) :
    mergeCandidateFrozen increaseWeight window n I D i =
      mergeCandidateFrozenList increaseWeight window n IL DL i := by
  cases increaseWeight
  · simp only [mergeCandidateFrozen_false, mergeCandidateFrozenList, Bool.false_eq_true, ↓reduceIte]
    exact smallestIndices_eq_take_of_pairwise_lt window
      (pairwise_lt_subsequentFrozenList n IL DL i)
      (toFinset_subsequentFrozenList hIL hDL i)
  · simp only [mergeCandidateFrozen_true, mergeCandidateFrozenList, ↓reduceIte]
    exact smallestIndices_eq_take_of_pairwise_lt window
      (pairwise_lt_weightIncreasingFrozenList n IL DL i)
      (toFinset_weightIncreasingFrozenList hIL hDL i)

/-- Sorted list of pre-transformable minimum-weight coset indices $\mathcal{I}_{w_{\min}}^*$. -/
@[expose] def preTransformableIndicesList (n : ℕ) (IL : List (Fin (2 ^ n))) :
    List (Fin (2 ^ n)) :=
  (minWeightIndicesList n IL).filter fun i ↦
    !(weightIncreasingFrozenList n IL [] i).isEmpty

private theorem sort_preTransformableIndices_eq_list {n : ℕ} {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hIL : IL.toFinset = I) :
    (preTransformableIndices n I).sort (· ≤ ·) = preTransformableIndicesList n IL := by
  refine sort_eq_of_pairwise_lt ((pairwise_lt_minWeightIndicesList n IL).filter _) ?_
  ext i
  rw [List.mem_toFinset, preTransformableIndicesList, List.mem_filter,
    mem_preTransformableIndices_iff, ← toFinset_minWeightIndicesList hIL, List.mem_toFinset]
  have hwf := toFinset_weightIncreasingFrozenList hIL List.toFinset_nil i
  rw [Finset.sdiff_empty] at hwf; rw [← hwf]
  cases weightIncreasingFrozenList n IL [] i <;> simp

private def candidatePairsList' (increaseWeight : Bool) (window n : ℕ)
    (I D : Finset (Fin (2 ^ n))) (iList : List (Fin (2 ^ n))) :
    List (Fin (2 ^ n) × Fin (2 ^ n)) :=
  iList.flatMap fun i ↦
    (mergeCandidateFrozen increaseWeight window n I D i).map fun f ↦ (i, f)

private theorem mem_candidatePairsList'_iff {increaseWeight : Bool} {window n : ℕ}
    {I D : Finset (Fin (2 ^ n))} {iList : List (Fin (2 ^ n))}
    {p : Fin (2 ^ n) × Fin (2 ^ n)} :
    p ∈ candidatePairsList' increaseWeight window n I D iList ↔
      p.1 ∈ iList ∧ p.2 ∈ mergeCandidateFrozen increaseWeight window n I D p.1 := by
  rcases p with ⟨i, f⟩
  simp only [candidatePairsList', List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi', _, hf', rfl, rfl⟩ ↦ ⟨hi', hf'⟩, fun ⟨hi, hf⟩ ↦ ⟨i, hi, f, hf, rfl, rfl⟩⟩

private noncomputable def evalCandidateStep' (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (acc : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)))
    (p : Fin (2 ^ n) × Fin (2 ^ n)) : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)) :=
  let R' := insert p R
  let dCand := rowMergedMinDist n I R'
  let aCand := rowMergedMinWeightCount n I R'
  if ImprovesSpectrum acc.1 acc.2.1 dCand aCand then (dCand, aCand, some p) else acc

/-- Computable accumulator update step evaluating one candidate merge pair `(i, f)`. -/
@[expose] def evalCandidateStepList (n : ℕ) (IL : List (Fin (2 ^ n)))
    (RL : List (Fin (2 ^ n) × Fin (2 ^ n)))
    (acc : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)))
    (p : Fin (2 ^ n) × Fin (2 ^ n)) : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)) :=
  let RL' := p :: RL
  let dCand := rowMergedMinDistList n IL RL'
  let aCand := rowMergedMinWeightCountList n IL RL'
  if (dCand == acc.1 && decide (aCand < acc.2.1)) || decide (acc.1 < dCand) then
    (dCand, aCand, some p)
  else
    acc

/-- Computable greedy inner scan returning `(d*, A*, optPair)` over candidate pairs. -/
@[expose] def bestMergeStepList (increaseWeight : Bool) (window n : ℕ)
    (IL DL : List (Fin (2 ^ n))) (RL : List (Fin (2 ^ n) × Fin (2 ^ n)))
    (dInit aInit : ℕ) : ℕ × ℕ × Option (Fin (2 ^ n) × Fin (2 ^ n)) :=
  ((preTransformableIndicesList n IL).flatMap fun i ↦
      (mergeCandidateFrozenList increaseWeight window n IL DL i).map fun f ↦ (i, f)).foldl
    (evalCandidateStepList n IL RL) (dInit, aInit, none)

private theorem bestMergeStep_eq_list (increaseWeight : Bool) (window n : ℕ)
    {I D : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    {IL DL : List (Fin (2 ^ n))} {RL : List (Fin (2 ^ n) × Fin (2 ^ n))}
    (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) (hDL : DL.toFinset = D)
    (hRL : RL.toFinset = R) (hR : ValidRowMerges I R) (dInit aInit : ℕ) :
    bestMergeStep increaseWeight window n I D R dInit aInit =
      bestMergeStepList increaseWeight window n IL DL RL dInit aInit := by
  have hlist :
      candidatePairsList' increaseWeight window n I D
          ((preTransformableIndices n I).sort (· ≤ ·)) =
        ((preTransformableIndicesList n IL).flatMap fun i ↦
          (mergeCandidateFrozenList increaseWeight window n IL DL i).map fun f ↦ (i, f)) := by
    rw [sort_preTransformableIndices_eq_list hIL]
    simp only [candidatePairsList', mergeCandidateFrozen_eq_list increaseWeight window n hIL hDL]
  let ps := candidatePairsList' increaseWeight window n I D
    ((preTransformableIndices n I).sort (· ≤ ·))
  have hps_valid : ∀ p ∈ ps, ValidRowMerges I (insert p R) := by
    intro p hp
    rw [mem_candidatePairsList'_iff, Finset.mem_sort] at hp
    have hpI : p.1 ∈ I :=
      minWeightIndices_subset n I (preTransformableIndices_subset_minWeightIndices n I hp.1)
    have hpF := mem_mergeCandidateFrozen_subsequent_frozen hp.2
    rw [validRowMerges_iff]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqR
    · exact ⟨hpI, hpF.1, hpF.2.1⟩
    · exact validRowMerges_iff.mp hR q hqR
  rw [bestMergeStep_def]
  change ps.foldl (evalCandidateStep' n I R) (dInit, aInit, none) = _
  rw [bestMergeStepList, ← hlist]
  suffices ∀ (qs : List (Fin (2 ^ n) × Fin (2 ^ n))),
      (∀ p ∈ qs, ValidRowMerges I (insert p R)) →
      ∀ acc, qs.foldl (evalCandidateStep' n I R) acc =
        qs.foldl (evalCandidateStepList n IL RL) acc from
    this ps hps_valid (dInit, aInit, none)
  intro qs hqs acc
  induction qs generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    have hq : ValidRowMerges I (insert q R) := hqs q List.mem_cons_self
    have hRL' : (q :: RL).toFinset = insert q R := by rw [List.toFinset_cons, hRL]
    have hstep : evalCandidateStep' n I R acc q = evalCandidateStepList n IL RL acc q := by
      simp only [evalCandidateStep', evalCandidateStepList,
        rowMergedMinDist_eq_rowMergedMinDistList hPair hIL hRL' hq,
        rowMergedMinWeightCount_eq_rowMergedMinWeightCountList hPair hIL hRL' hq,
        improvesSpectrum_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [List.foldl_cons, hstep]
    exact ih (fun p hp ↦ hqs p (List.mem_cons_of_mem q hp)) _

/-- Fuel-bounded recursive list loop for windowed greedy row-merge selection. -/
@[expose] def mergeRowsWindowedListAux (window n : ℕ) (IL : List (Fin (2 ^ n))) :
    ℕ → List (Fin (2 ^ n)) → List (Fin (2 ^ n) × Fin (2 ^ n)) → ℕ → ℕ → Bool →
      List (Fin (2 ^ n) × Fin (2 ^ n))
  | 0, _, RL, _, _, _ => RL
  | fuel + 1, DL, RL, dStar, aStar, increaseWeight =>
    let step := bestMergeStepList increaseWeight window n IL DL RL dStar aStar
    if (step.1 == dStar && decide (step.2.1 < aStar)) || decide (dStar < step.1) then
      match step.2.2 with
      | some p =>
        mergeRowsWindowedListAux window n IL fuel (p.2 :: DL) (p :: RL)
          step.1 step.2.1 increaseWeight
      | none => RL
    else if increaseWeight then
      mergeRowsWindowedListAux window n IL fuel DL RL dStar aStar false
    else
      RL

/-- Pure list-based evaluation mirror of `mergeRowsWindowed`. -/
@[expose] def mergeRowsWindowedList (window n : ℕ) (IL : List (Fin (2 ^ n))) :
    List (Fin (2 ^ n) × Fin (2 ^ n)) :=
  mergeRowsWindowedListAux window n IL (2 * 2 ^ n + 3) [] []
    (rowMergedMinDistList n IL []) (rowMergedMinWeightCountList n IL []) true

private theorem toFinset_mergeRowsWindowedListAux (window n : ℕ) {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) :
    ∀ (fuel : ℕ) (D : Finset (Fin (2 ^ n))) (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
      (DL : List (Fin (2 ^ n))) (RL : List (Fin (2 ^ n) × Fin (2 ^ n)))
      (dStar aStar : ℕ) (increaseWeight : Bool),
      DL.toFinset = D → RL.toFinset = R → ValidRowMerges I R →
      (if increaseWeight then 1 else 0) * (2 ^ n + 1) + (frozenSet I \ D).card < fuel →
      (mergeRowsWindowedListAux window n IL fuel DL RL dStar aStar increaseWeight).toFinset =
        mergeRowsWindowedLoop window n I D R dStar aStar increaseWeight
  | 0, _, _, _, _, _, _, _, _, _, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, D, R, DL, RL, dStar, aStar, increaseWeight, hDL, hRL, hValid, hlt => by
    have hcard_le : (frozenSet I \ D).card ≤ 2 ^ n :=
      (Finset.card_le_univ _).trans (by simp)
    rw [mergeRowsWindowedLoop_eq, mergeRowsWindowedListAux]
    have hstep_eq := bestMergeStep_eq_list increaseWeight window n hPair hIL hDL hRL hValid
      dStar aStar
    have hspec := bestMergeStep_spec increaseWeight window n I D R dStar aStar
    dsimp only at hspec ⊢
    rw [← hstep_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      ← improvesSpectrum_iff]
    split_ifs with hImp hInc
    · cases hopt : (bestMergeStep increaseWeight window n I D R dStar aStar).2.2 with
      | none => exact hRL
      | some p =>
        rw [hopt] at hspec
        have hpI : p.1 ∈ I :=
          minWeightIndices_subset n I (preTransformableIndices_subset_minWeightIndices n I hspec.1)
        have hpF := mem_mergeCandidateFrozen_subsequent_frozen hspec.2.1
        have hlt_card := card_frozenSet_sdiff_insert_lt_eval (I := I) hpF.1 hpF.2.2
        have hValid' : ValidRowMerges I (insert p R) := by
          rw [validRowMerges_iff]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqR
          · exact ⟨hpI, hpF.1, hpF.2.1⟩
          · exact validRowMerges_iff.mp hValid q hqR
        have hDL' : (p.2 :: DL).toFinset = insert p.2 D := by rw [List.toFinset_cons, hDL]
        have hRL' : (p :: RL).toFinset = insert p R := by rw [List.toFinset_cons, hRL]
        exact toFinset_mergeRowsWindowedListAux window n hPair hIL fuel
          (insert p.2 D) (insert p R) (p.2 :: DL) (p :: RL) _ _ increaseWeight
          hDL' hRL' hValid' (by omega)
    · subst hInc
      simp only [↓reduceIte, one_mul] at hlt
      refine toFinset_mergeRowsWindowedListAux window n hPair hIL fuel D R DL RL
        dStar aStar false hDL hRL hValid ?_
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; omega
    · have hinc_false : increaseWeight = false := by
        cases increaseWeight; exacts [rfl, (hInc rfl).elim]
      subst hinc_false; exact hRL

/-- The finite set of row-merges produced by `mergeRowsWindowedList` equals `mergeRowsWindowed`. -/
theorem toFinset_mergeRowsWindowedList (window n : ℕ) {I : Finset (Fin (2 ^ n))}
    {IL : List (Fin (2 ^ n))} (hPair : IL.Pairwise (· < ·)) (hIL : IL.toFinset = I) :
    (mergeRowsWindowedList window n IL).toFinset = mergeRowsWindowed window n I := by
  have hvalid0 : ValidRowMerges I ∅ := validRowMerges_empty I
  have hcard_le : (frozenSet I \ ∅).card ≤ 2 ^ n :=
    (Finset.card_le_univ _).trans (by simp)
  rw [mergeRowsWindowed_def, mergeRowsWindowedList,
    rowMergedMinDist_eq_rowMergedMinDistList hPair hIL List.toFinset_nil hvalid0,
    rowMergedMinWeightCount_eq_rowMergedMinWeightCountList hPair hIL List.toFinset_nil hvalid0]
  refine toFinset_mergeRowsWindowedListAux window n hPair hIL (2 * 2 ^ n + 3)
    ∅ ∅ [] [] _ _ true List.toFinset_nil List.toFinset_nil hvalid0 ?_
  simp only [↓reduceIte, one_mul]; omega

/-! ### Concrete $N = 16$ Counterexample and Two-Index Window Equivalence -/

private theorem pairwise_three_fifteen :
    ([3, 15] : List (Fin (2 ^ 4))).Pairwise (· < ·) := by decide

private theorem toFinset_three_fifteen :
    ([3, 15] : List (Fin (2 ^ 4))).toFinset = {3, 15} := by
  ext x; fin_cases x <;> decide

/-- The plain $[16, 2]_2$ polar code $\mathcal{P}(4, \{3, 15\})$ has minimum distance $4$ and a
single minimum-weight codeword ($A_4 = 1$). -/
theorem plain_spectrum_four_three_fifteen :
    rowMergedMinDist 4 ({3, 15} : Finset (Fin (2 ^ 4))) ∅ = 4 ∧
      rowMergedMinWeightCount 4 ({3, 15} : Finset (Fin (2 ^ 4))) ∅ = 1 := by
  have hv : ValidRowMerges ({3, 15} : Finset (Fin (2 ^ 4))) ∅ := validRowMerges_empty _
  rw [rowMergedMinDist_eq_rowMergedMinDistList pairwise_three_fifteen toFinset_three_fifteen
      List.toFinset_nil hv,
    rowMergedMinWeightCount_eq_rowMergedMinWeightCountList pairwise_three_fifteen
      toFinset_three_fifteen List.toFinset_nil hv]
  decide

/-- Merging $(3, 14)$ on $\mathcal{I} = \{3, 15\}$ at $n = 4$ doubles the minimum distance to $8$
with $A_8 = 2$. -/
theorem merged_spectrum_four_three_fifteen_fourteen :
    rowMergedMinDist 4 ({3, 15} : Finset (Fin (2 ^ 4))) {(3, 14)} = 8 ∧
      rowMergedMinWeightCount 4 ({3, 15} : Finset (Fin (2 ^ 4))) {(3, 14)} = 2 := by
  have hv : ValidRowMerges ({3, 15} : Finset (Fin (2 ^ 4))) {(3, 14)} := by
    simp [validRowMerges_iff]
  have hRL : ([(3, 14)] : List (Fin (2 ^ 4) × Fin (2 ^ 4))).toFinset = {(3, 14)} := by
    ext p; simp
  rw [rowMergedMinDist_eq_rowMergedMinDistList pairwise_three_fifteen toFinset_three_fifteen hRL hv,
    rowMergedMinWeightCount_eq_rowMergedMinWeightCountList pairwise_three_fifteen
      toFinset_three_fifteen hRL hv]
  decide

/-- Genuine $[16, 2]_2$ counterexample to the literal outer acceptance condition
$A_{d_{\min}}^* < A_{d_{\min}}^{**}$: on $n = 4$, $\mathcal{I} = \{3, 15\}$, `literalMergeRows`
rejects the distance-doubling row merge because $A_8 = 2 \not< 1 = A_4$, returning $\emptyset$ with
$d_{\min} = 4$, whereas repaired `mergeRows` selects $\{(3, 13)\}$ and achieves $d_{\min} = 8$. -/
theorem erratum2_literalMergeRows_rejects_distance_increase :
    literalMergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4))) = ∅ ∧
      rowMergedMinDist 4 ({3, 15} : Finset (Fin (2 ^ 4)))
        (literalMergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4)))) = 4 ∧
      mergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4))) = {(3, 13)} ∧
      rowMergedMinDist 4 ({3, 15} : Finset (Fin (2 ^ 4)))
        (mergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4)))) = 8 := by
  have hv0 : ValidRowMerges ({3, 15} : Finset (Fin (2 ^ 4))) ∅ := validRowMerges_empty _
  have hs1 : bestMergeStep true (2 ^ 4) 4 ({3, 15} : Finset (Fin (2 ^ 4))) ∅ ∅ 4 1 =
      (8, 2, some (3, 13)) := by
    rw [bestMergeStep_eq_list true (2 ^ 4) 4 pairwise_three_fifteen toFinset_three_fifteen
      List.toFinset_nil List.toFinset_nil hv0 4 1]
    decide
  have hs2 : bestMergeStep false (2 ^ 4) 4 ({3, 15} : Finset (Fin (2 ^ 4))) ∅ ∅ 8 2 =
      (8, 2, none) := by
    rw [bestMergeStep_eq_list false (2 ^ 4) 4 pairwise_three_fifteen toFinset_three_fifteen
      List.toFinset_nil List.toFinset_nil hv0 8 2]
    decide
  have hlit : literalMergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4))) = ∅ := by
    rw [literalMergeRows_def, plain_spectrum_four_three_fifteen.1,
      plain_spectrum_four_three_fifteen.2]
    rw [literalMergeRowsLoop_eq]; dsimp only
    rw [hs1]
    have hlt1 : ¬ ((8, 2, some ((3, 13) : Fin 16 × Fin 16)).2.1 < 1) := by decide
    simp only [hlt1, ↓reduceIte]
    rw [literalMergeRowsLoop_eq]; dsimp only
    rw [hs2]
    have hlt2 : ¬ ((8, 2, (none : Option (Fin 16 × Fin 16))).2.1 < 2) := by decide
    simp only [hlt2, ↓reduceIte, Bool.false_eq_true]
  have hrep_list : mergeRowsWindowedList (2 ^ 4) 4 [3, 15] = [(3, 13)] := by decide
  have hrep : mergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4))) = {(3, 13)} := by
    rw [mergeRows_def,
      ← toFinset_mergeRowsWindowedList (2 ^ 4) 4 pairwise_three_fifteen toFinset_three_fifteen,
      hrep_list]
    ext p; simp
  have hv_rep : ValidRowMerges ({3, 15} : Finset (Fin (2 ^ 4))) {(3, 13)} := by
    simp [validRowMerges_iff]
  have hRL_rep : ([(3, 13)] : List (Fin (2 ^ 4) × Fin (2 ^ 4))).toFinset = {(3, 13)} := by
    ext p; simp
  refine ⟨hlit, ?_, hrep, ?_⟩
  · rw [hlit]; exact plain_spectrum_four_three_fifteen.1
  · rw [hrep, rowMergedMinDist_eq_rowMergedMinDistList pairwise_three_fifteen
      toFinset_three_fifteen hRL_rep hv_rep]
    decide

/-- On $n = 4$, $\mathcal{I} = \{3, 15\}$, the weight-increasing pool $\mathcal{F}_3^* =
\{12, 13, 14\}$ has cardinality $3 > 2$, yet the two-index simplification `mergeRowsTwo` produces
the exact same row-merge set $\{(3, 13)\}$ as full `mergeRows`. -/
theorem mergeRowsTwo_eq_mergeRows_four_three_fifteen :
    (weightIncreasingFrozen 4 ({3, 15} : Finset (Fin (2 ^ 4))) 3).card = 3 ∧
      mergeRowsTwo 4 ({3, 15} : Finset (Fin (2 ^ 4))) =
        mergeRows 4 ({3, 15} : Finset (Fin (2 ^ 4))) := by
  refine ⟨?_, ?_⟩
  · have hwf := toFinset_weightIncreasingFrozenList toFinset_three_fifteen List.toFinset_nil 3
    rw [Finset.sdiff_empty] at hwf
    have hnd : (weightIncreasingFrozenList 4 [3, 15] [] 3).Nodup :=
      (pairwise_lt_weightIncreasingFrozenList 4 [3, 15] [] 3).imp ne_of_lt
    rw [← hwf, List.toFinset_card_of_nodup hnd]
    decide
  · have h2 : mergeRowsWindowedList 2 4 [3, 15] = [(3, 13)] := by decide
    have h16 : mergeRowsWindowedList (2 ^ 4) 4 [3, 15] = [(3, 13)] := by decide
    rw [mergeRowsTwo_def, mergeRows_def,
      ← toFinset_mergeRowsWindowedList 2 4 pairwise_three_fifteen toFinset_three_fifteen,
      ← toFinset_mergeRowsWindowedList (2 ^ 4) 4 pairwise_three_fifteen toFinset_three_fifteen,
      h2, h16]

end Papers.arxiv_2312_14749

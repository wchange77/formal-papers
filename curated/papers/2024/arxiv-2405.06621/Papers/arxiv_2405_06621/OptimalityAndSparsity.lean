module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2405_06621.SublinearConstruction

import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Field-Size Optimality and Binary Variant (`arXiv:2405.06621`)

Formalization of Section IV Theorem 4 and the binary construction $H_{\mathrm{bin}}$ and its rate
optimality of Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar,
*On Streaming Codes for Simultaneously Correcting Burst and Random Erasures*,
`extended_v1.tex` (`arXiv:2405.06621v1`, lines 413–438). Section IV
Theorem 5 (sparsity optimality of Construction I) is formalized in
`Papers/arxiv_2405_06621/SparsityOptimality.lean`.

## Main declarations

* `Papers.arxiv_2405_06621.three_le_card_of_isTwoBurstRecoverable`,
  `Papers.arxiv_2405_06621.not_exists_twoBurst_zmodTwo_of_two_mul_lt`,
  `Papers.arxiv_2405_06621.constructionOne_min_field_size_of_le_three_mul`:
  Theorem 4 showing no $[n, n - (b + 1)]$ binary
  $(b, 1)$-code exists for $n > 2b$ when $1 < b$, hence Construction I achieves the minimum field
  size for $b + 1 < n \le 3b$ and $1 < b$.
* `Papers.arxiv_2405_06621.zmodTwoRepetitionThree`,
  `Papers.arxiv_2405_06621.zmodTwoRepetitionThree_counterexample_thmFour`:
  compiling binary `[3, 1, 3]` `(1, 1)`-code counterexample at the omitted `b = 1, n = 3` case of
  Theorem 4.
* `Papers.arxiv_2405_06621.ceilLog2`, `Papers.arxiv_2405_06621.binaryTuple`,
  `Papers.arxiv_2405_06621.binaryConstructionParityCheck`,
  `Papers.arxiv_2405_06621.binaryConstructionCode`,
  `Papers.arxiv_2405_06621.binaryConstructionParityCheck_example`,
  `Papers.arxiv_2405_06621.isTwoBurstRecoverable_binaryConstructionCode`,
  `Papers.arxiv_2405_06621.rank_binaryConstructionParityCheck`,
  `Papers.arxiv_2405_06621.finrank_binaryConstructionCode_one`,
  `Papers.arxiv_2405_06621.finrank_le_finrank_binaryConstructionCode_of_lt_three_mul`,
  `Papers.arxiv_2405_06621.binaryConstructionCode_rank_drop_example`:
  the binary construction $H_{\mathrm{bin}}$, its concrete `[8, 3]` example, $(b_1, b_2)$-code
  recoverability, exact rank and dimension, and rate optimality among binary $(b, 1)$-codes for
  $b + 1 < n < 3b$.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  * Theorem `\label{thm:binary_to_ternary_optimality}` (lines 413–423):
    `three_le_card_of_isTwoBurstRecoverable`,
    `not_exists_twoBurst_zmodTwo_of_two_mul_lt`,
    `constructionOne_min_field_size_of_le_three_mul`,
    `zmodTwoRepetitionThree_counterexample_thmFour`.
  * Binary construction $H_{\mathrm{bin}}$ (lines 425–438):
    `binaryConstructionParityCheck`, `binaryConstructionCode`,
    `binaryConstructionParityCheck_example`, `isTwoBurstRecoverable_binaryConstructionCode`,
    `finrank_binaryConstructionCode_one`,
    `finrank_le_finrank_binaryConstructionCode_of_lt_three_mul`.

## Formalization Notes

* In Section IV Theorem 4 (`\label{thm:binary_to_ternary_optimality}`, line 415), the statement
  requires $1 < b$ (as stated in the proof on line 418: "for any $b > 1$"); at $b = 1, n = 3$, the
  binary $[3, 1, 3]$ repetition code is a $(1, 1)$-code over $\mathbb{F}_2$
  (`zmodTwoRepetitionThree_counterexample_thmFour`).
* In the binary construction $H_{\mathrm{bin}}$ (line 425), when $b_2 > 1$ and the final partial
  block omits some residue modulo $b_2$, the bottom rows can drop below full row rank, giving
  $\dim \ge n - (b_1 + b_2 \lceil \log_2 l_{(n, b_1)} \rceil)$ (with equality for $b_2 = 1$ or
  when $b_1 \cdot 2^{\lceil \log_2 l_{(n, b_1)} \rceil - 1} + b_2 \le n$).
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Section IV Theorem 4: Field-size optimality for `(b + 1) < n ≤ 3 * b` (`1 < b`) -/

section TheoremFour

private lemma exists_rowReduce_first_systematic {F : Type*} [Field F] {n m : ℕ}
    (hm : m ≤ n) (H : Matrix (Fin m) (Fin n) F)
    (hli : LinearIndepOn F H.col {i : Fin n | i.1 < m}) :
    ∃ H' : Matrix (Fin m) (Fin n) F,
      H'.checkedBy = H.checkedBy ∧
      (∀ r c : Fin m, H' r (Fin.castLE hm c) = if r = c then 1 else 0) := by
  let f : Fin m → Fin n := Fin.castLE hm
  have hrange : Set.range f = {i : Fin n | i.1 < m} := by
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
  have hli_f : LinearIndependent F (H.submatrix id f).col :=
    (linearIndepOn_range_iff (Fin.castLE_injective hm) H.col).mp (hrange ▸ hli)
  have hunit : IsUnit (H.submatrix id f) := Matrix.linearIndependent_col_iff_isUnit.mp hli_f
  have hdet : IsUnit (H.submatrix id f).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_unit : IsUnit (H.submatrix id f)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact IsUnit.ringInverse hdet
  refine ⟨(H.submatrix id f)⁻¹ * H, Matrix.checkedBy_mul_of_isUnit hinv_unit H, fun r c ↦ ?_⟩
  have hsub : ((H.submatrix id f)⁻¹ * H).submatrix id f = 1 := by
    rw [Matrix.submatrix_mul _ _ id id f Function.bijective_id, Matrix.submatrix_id_id]
    exact Matrix.nonsing_inv_mul _ hdet
  simpa [Matrix.submatrix_apply, Matrix.one_apply, f] using congrFun (congrFun hsub r) c

/-- In a left-systematic `(b + 1) × n` parity-check matrix `[I_{b+1} | P]` of a `(b, 1)`-code
(`1 ≤ b`, `b + 1 < n`), every parity column `j ≥ b + 1` has nonzero top and bottom entries. -/
theorem left_systematic_top_bot_ne_zero {F : Type*} [Field F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b + 1 < n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy)
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn.le c) = if r = c then 1 else 0)
    {j : Fin n} (hj : b + 1 ≤ j.1) :
    H 0 j ≠ 0 ∧ H ⟨b, Nat.lt_succ_self b⟩ j ≠ 0 := by
  constructor
  · intro h0
    let E : Set (Fin n) := insert j {i : Fin n | 1 ≤ i.1 ∧ i.1 < b + 1}
    have hpat : IsTwoBurstPattern n b 1 E := ⟨1, j.1, fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩
      · simp only [Set.mem_ofPred_eq] at hx'
        exact Or.inl ⟨hx'.1, by omega⟩⟩
    have hli : LinearIndepOn F H.col E := hrec.linearIndepOn_col hpat
    rw [linearIndepOn_iff'] at hli
    let t : Finset (Fin n) :=
      insert j (Finset.image (fun r : Fin b ↦ ⟨r.1 + 1, by have := r.2; omega⟩) Finset.univ)
    have hts : (t : Set (Fin n)) ⊆ E := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, t] at hx
      rcases hx with rfl | ⟨r, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨Nat.le_add_left 1 r.1, Nat.add_lt_add_right r.2 1⟩
    let g : Fin n → F := fun i ↦
      if i = j then 1 else if hi : 1 ≤ i.1 ∧ i.1 < b + 1 then -H ⟨i.1, hi.2⟩ j else 0
    have hj_not_img :
        j ∉ Finset.image (fun r : Fin b ↦ (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n))
          Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro r hr
      have hv := congrArg Fin.val hr
      dsimp only at hv
      have := r.2
      omega
    have hsum : ∑ i ∈ t, g i • H.col i = 0 := by
      rw [Finset.sum_insert hj_not_img]
      have himg :
          ∑ i ∈ Finset.image (fun r : Fin b ↦ (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n))
              Finset.univ, g i • H.col i =
            ∑ r : Fin b, (-H ⟨r.1 + 1, by have := r.2; omega⟩ j) •
              H.col ⟨r.1 + 1, by have := r.2; omega⟩ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hne : (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n) ≠ j := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv; have := r.2; omega
          have hrange : 1 ≤ (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n).1 ∧
              (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n).1 < b + 1 :=
            ⟨Nat.le_add_left 1 r.1, Nat.add_lt_add_right r.2 1⟩
          simp [g, hne, hrange]
        · intro r₁ _ r₂ _ h
          exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
      rw [himg]
      ext row
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Finset.sum_apply,
        Pi.zero_apply, g, ↓reduceIte, one_mul]
      by_cases hrow : row.1 = 0
      · have hrow0 : row = 0 := Fin.ext hrow
        rw [hrow0, h0, zero_add]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : (0 : Fin (b + 1)) ≠ ⟨r.1 + 1, by have := r.2; omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        have hcol := hI 0 ⟨r.1 + 1, by have := r.2; omega⟩
        have heq_cast : Fin.castLE hbn.le (⟨r.1 + 1, by have := r.2; omega⟩ : Fin (b + 1)) =
            (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n) := Fin.ext rfl
        rw [heq_cast, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at hcol
        rw [hcol, mul_zero]
      · have hr_lt : row.1 - 1 < b := by have := row.2; omega
        let r₀ : Fin b := ⟨row.1 - 1, hr_lt⟩
        rw [Finset.sum_eq_single r₀]
        · have hidx : (⟨r₀.1 + 1, by have := r₀.2; omega⟩ : Fin (b + 1)) = row :=
            Fin.ext (by dsimp only [r₀]; omega)
          have hcol := hI row ⟨r₀.1 + 1, by have := r₀.2; omega⟩
          have heq_cast : Fin.castLE hbn.le (⟨r₀.1 + 1, by have := r₀.2; omega⟩ : Fin (b + 1)) =
              (⟨r₀.1 + 1, by have := r₀.2; omega⟩ : Fin n) := Fin.ext rfl
          rw [heq_cast, ite_eq_left_iff.mpr fun hne ↦ absurd hidx.symm hne] at hcol
          have hr₀_eq : (⟨r₀.1 + 1, by have := r₀.2; omega⟩ : Fin (b + 1)) = row := hidx
          rw [hcol, hr₀_eq]
          ring
        · intro r _ hr
          have hne : row ≠ ⟨r.1 + 1, by have := r.2; omega⟩ := fun h ↦ hr (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [r₀] at hv ⊢; omega))
          have hcol := hI row ⟨r.1 + 1, by have := r.2; omega⟩
          have heq_cast : Fin.castLE hbn.le (⟨r.1 + 1, by have := r.2; omega⟩ : Fin (b + 1)) =
              (⟨r.1 + 1, by have := r.2; omega⟩ : Fin n) := Fin.ext rfl
          rw [heq_cast, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at hcol
          rw [hcol, mul_zero]
        · intro hns; exact absurd (Finset.mem_univ _) hns
    have hgj : g j = 0 := hli t g hts hsum j (Finset.mem_insert_self _ _)
    simp [g] at hgj
  · intro hb0
    let E : Set (Fin n) := insert j {i : Fin n | i.1 < b}
    have hpat : IsTwoBurstPattern n b 1 E := ⟨0, j.1, fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩
      · simp only [Set.mem_ofPred_eq] at hx'
        exact Or.inl ⟨Nat.zero_le _, by simpa using hx'⟩⟩
    have hli : LinearIndepOn F H.col E := hrec.linearIndepOn_col hpat
    rw [linearIndepOn_iff'] at hli
    let t : Finset (Fin n) :=
      insert j (Finset.image (fun r : Fin b ↦ ⟨r.1, by have := r.2; omega⟩) Finset.univ)
    have hts : (t : Set (Fin n)) ⊆ E := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, t] at hx
      rcases hx with rfl | ⟨r, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ r.2
    let g : Fin n → F := fun i ↦
      if i = j then 1 else if hi : i.1 < b then -H ⟨i.1, by omega⟩ j else 0
    have hj_not_img :
        j ∉ Finset.image (fun r : Fin b ↦ (⟨r.1, by have := r.2; omega⟩ : Fin n))
          Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro r hr
      have hv := congrArg Fin.val hr
      dsimp only at hv
      have := r.2
      omega
    have hsum : ∑ i ∈ t, g i • H.col i = 0 := by
      rw [Finset.sum_insert hj_not_img]
      have himg :
          ∑ i ∈ Finset.image (fun r : Fin b ↦ (⟨r.1, by have := r.2; omega⟩ : Fin n)) Finset.univ,
              g i • H.col i =
            ∑ r : Fin b, (-H ⟨r.1, by omega⟩ j) • H.col ⟨r.1, by have := r.2; omega⟩ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hne : (⟨r.1, by have := r.2; omega⟩ : Fin n) ≠ j := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv; have := r.2; omega
          simp [g, hne, r.2]
        · intro r₁ _ r₂ _ h
          exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
      rw [himg]
      ext row
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Finset.sum_apply,
        Pi.zero_apply, g, ↓reduceIte, one_mul]
      by_cases hrow : row.1 < b
      · let r₀ : Fin b := ⟨row.1, hrow⟩
        rw [Finset.sum_eq_single r₀]
        · have hidx : (⟨r₀.1, by omega⟩ : Fin (b + 1)) = row := Fin.ext rfl
          have hcol := hI row ⟨r₀.1, by omega⟩
          have heq_cast : Fin.castLE hbn.le (⟨r₀.1, by omega⟩ : Fin (b + 1)) =
              (⟨r₀.1, by have := r₀.2; omega⟩ : Fin n) := Fin.ext rfl
          rw [heq_cast, ite_eq_left_iff.mpr fun hne ↦ absurd hidx.symm hne] at hcol
          rw [hcol, hidx]
          ring
        · intro r _ hr
          have hne : row ≠ ⟨r.1, by omega⟩ := fun h ↦ hr (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [r₀] at hv ⊢; omega))
          have hcol := hI row ⟨r.1, by omega⟩
          have heq_cast : Fin.castLE hbn.le (⟨r.1, by omega⟩ : Fin (b + 1)) =
              (⟨r.1, by have := r.2; omega⟩ : Fin n) := Fin.ext rfl
          rw [heq_cast, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at hcol
          rw [hcol, mul_zero]
        · intro hns; exact absurd (Finset.mem_univ _) hns
      · have hrowb : row = ⟨b, Nat.lt_succ_self b⟩ := by
          apply Fin.ext; have := row.2; dsimp only; omega
        rw [hrowb, hb0, zero_add]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)) ≠ ⟨r.1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; have := r.2; omega
        have hcol := hI ⟨b, Nat.lt_succ_self b⟩ ⟨r.1, by omega⟩
        have heq_cast : Fin.castLE hbn.le (⟨r.1, by omega⟩ : Fin (b + 1)) =
            (⟨r.1, by have := r.2; omega⟩ : Fin n) := Fin.ext rfl
        rw [heq_cast, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at hcol
        rw [hcol, mul_zero]
    have hgj : g j = 0 := hli t g hts hsum j (Finset.mem_insert_self _ _)
    simp [g] at hgj

/-- **Theorem 4 (`\label{thm:binary_to_ternary_optimality}`, lines 413–423)**:
for `1 < b` and `2 * b < n`, every `[n, n - (b + 1)]` `(b, 1)`-code over a finite field `F`
satisfies `3 ≤ Fintype.card F` (no binary code exists). -/
theorem three_le_card_of_isTwoBurstRecoverable {F : Type*} [Field F] [Fintype F] {b n : ℕ}
    (hb : 1 < b) (hn : 2 * b < n) {C : TauCeti.LinearCode F (Fin n)}
    (hdim : Module.finrank F C = n - (b + 1)) (hrec : IsTwoBurstRecoverable b 1 C) :
    3 ≤ Fintype.card F := by
  classical
  by_contra hlt
  have hq_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : Fintype.card F = 2 := by omega
  have hbn : b + 1 < n := by omega
  obtain ⟨H₀, hH₀_pcm, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hC_sub_eq : Fintype.card (Fin n) - Module.finrank F C = b + 1 := by
    rw [Fintype.card_fin, hdim]; omega
  let e_row : Fin (Fintype.card (Fin n) - Module.finrank F C) ≃ Fin (b + 1) :=
    finCongr hC_sub_eq
  let H₁ : Matrix (Fin (b + 1)) (Fin n) F := H₀.reindex e_row (Equiv.refl _)
  have hH₁_eq : H₁.checkedBy = C := by
    have hgen : H₁.generatedBy = H₀.generatedBy := by
      ext x
      simp only [Matrix.mem_generatedBy_iff]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨a ∘ e_row, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a ∘ e_row.symm, ?_⟩⟩
      · ext i
        rw [← ha]
        simp only [Matrix.vecMul, dotProduct, H₁, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.coe_refl, id_eq]
        exact Fintype.sum_equiv e_row _ _ fun r ↦ by simp
      · ext i
        rw [← ha]
        simp only [Matrix.vecMul, dotProduct, H₁, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.coe_refl, id_eq]
        exact Fintype.sum_equiv e_row.symm _ _ fun r ↦ by simp
    exact (Matrix.checkedBy_eq_of_generatedBy_eq hgen).trans
      ((TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH₀_pcm)
  have hrec₁ : IsTwoBurstRecoverable b 1 H₁.checkedBy := hH₁_eq ▸ hrec
  have hli_first : LinearIndepOn F H₁.col {i : Fin n | i.1 < b + 1} := by
    refine hrec₁.linearIndepOn_col ⟨0, b, fun i hi ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hi
    by_cases hi1 : i.1 < b
    · exact Or.inl ⟨Nat.zero_le _, by simpa using hi1⟩
    · exact Or.inr ⟨by omega, hi⟩
  obtain ⟨H, hH_eq, hI⟩ := exists_rowReduce_first_systematic hbn.le H₁ hli_first
  have hrecH : IsTwoBurstRecoverable b 1 H.checkedBy := (hH_eq.trans hH₁_eq) ▸ hrec
  have hcard2 : ∀ x : F, x ≠ 0 → x = 1 := fun x hx ↦ by
    have hu : ({0, 1} : Finset F) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_pair zero_ne_one, Finset.card_univ, hq2]
    have hmem : x ∈ ({0, 1} : Finset F) := hu.symm ▸ Finset.mem_univ x
    rcases Finset.mem_insert.mp hmem with rfl | h1
    · exact absurd rfl hx
    · exact Finset.mem_singleton.mp h1
  have hentries : ∀ j : Fin n, b + 1 ≤ j.1 →
      H 0 j = 1 ∧ H ⟨b, Nat.lt_succ_self b⟩ j = 1 := by
    intro j hj
    obtain ⟨h0, hb_ne⟩ := left_systematic_top_bot_ne_zero (by omega : 1 ≤ b) hbn hrecH hI hj
    exact ⟨hcard2 _ h0, hcard2 _ hb_ne⟩
  have h1_lt : 1 < n := by omega
  let c₁ : Fin n := ⟨1, h1_lt⟩
  let E : Set (Fin n) := insert c₁ {j : Fin n | b + 1 ≤ j.1 ∧ j.1 < 2 * b + 1}
  have hpat : IsTwoBurstPattern n b 1 E := ⟨b + 1, 1, fun i hi ↦ by
    rcases Set.mem_insert_iff.mp hi with rfl | hi'
    · exact Or.inr ⟨le_rfl, Nat.lt_succ_self 1⟩
    · simp only [Set.mem_ofPred_eq] at hi'
      exact Or.inl ⟨hi'.1, by omega⟩⟩
  have hliE : LinearIndepOn F H.col E := hrecH.linearIndepOn_col hpat
  let B : Finset (Fin n) :=
    Finset.image (fun m : Fin b ↦ (⟨b + 1 + m.1, by have := m.2; omega⟩ : Fin n)) Finset.univ
  have hB_card : B.card = b := by
    rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)), Finset.card_fin]
  have hc₁_not_B : c₁ ∉ B := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, B]
    intro m hm
    have hv := congrArg Fin.val hm
    dsimp only [c₁] at hv
    omega
  let φ : Fin n → (Fin (b - 1) → F) := fun j r ↦
    if r.1 = 0 then H 0 j else H ⟨r.1 + 1, by omega⟩ j
  let L : (Fin n → F) →ₗ[F] (Fin (b - 1) → F) :=
    { toFun := fun g r ↦ ∑ j ∈ B, g j * φ j r
      map_add' := fun g₁ g₂ ↦ by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by
        ext r; simp [Finset.mul_sum, mul_assoc] }
  let S : Submodule F (Fin n → F) :=
    { carrier := {g : Fin n → F | ∀ j, j ∉ B → g j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      smul_mem' := fun a _ hx j hj ↦ by simp [hx j hj] }
  have hS_dim : Module.finrank F S = B.card := by
    let e : S ≃ₗ[F] (B → F) :=
      { toFun := fun g j ↦ g.1 j.1
        invFun := fun f ↦ ⟨fun j ↦ if hj : j ∈ B then f ⟨j, hj⟩ else 0,
          fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj⟩
        left_inv := fun g ↦ by
          ext j; by_cases hj : j ∈ B <;> simp [hj, g.2 j]
        right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hL_not_inj : ¬ Function.Injective (L.domRestrict S) := by
    intro hinj
    have hdim_le : Module.finrank F S ≤ Module.finrank F (Fin (b - 1) → F) := by
      have h := LinearMap.finrank_range_of_inj hinj
      exact h ▸ Submodule.finrank_le _
    rw [hS_dim, hB_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_le
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hL_not_inj
  push Not at hL_not_inj
  obtain ⟨⟨g, hgS⟩, hg_ker, hg_ne⟩ := hL_not_inj
  have hg_B : ∃ j₀ ∈ B, g j₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hg_ne
    ext j
    by_cases hj : j ∈ B
    · exact h0 j hj
    · exact hgS j hj
  obtain ⟨j₀, hj₀_B, hj₀_ne⟩ := hg_B
  rw [LinearMap.mem_ker] at hg_ker
  change L g = 0 at hg_ker
  have hg_row0 : ∑ j ∈ B, g j * H 0 j = 0 := by
    have h0 := congr_fun hg_ker ⟨0, by omega⟩
    simpa [L, φ] using h0
  have hg_rowb : ∑ j ∈ B, g j * H ⟨b, Nat.lt_succ_self b⟩ j = 0 := by
    have heq : ∑ j ∈ B, g j * H ⟨b, Nat.lt_succ_self b⟩ j = ∑ j ∈ B, g j * H 0 j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ge : b + 1 ≤ j.1 := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, B] at hj
        obtain ⟨m, rfl⟩ := hj; dsimp only; omega
      have hent := hentries j hj_ge
      rw [hent.1, hent.2]
    exact heq.trans hg_row0
  have hg_row_other : ∀ r : Fin (b + 1), r.1 ≠ 1 → ∑ j ∈ B, g j * H r j = 0 := by
    intro r hr
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = (0 : Fin (b + 1)) := Fin.ext hr0
      rw [hr_eq]; exact hg_row0
    · by_cases hrb : r.1 = b
      · have hr_eq : r = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hrb
        rw [hr_eq]; exact hg_rowb
      · have hr_sub : r.1 - 1 < b - 1 := by have := r.2; omega
        have hr_pos : 0 < r.1 - 1 := by omega
        have h0 := congr_fun hg_ker ⟨r.1 - 1, hr_sub⟩
        have hr_eq : (⟨(r.1 - 1) + 1, by omega⟩ : Fin (b + 1)) = r :=
          Fin.ext (by dsimp only; omega)
        simpa [L, φ, hr_pos.ne', hr_eq] using h0
  let t : Finset (Fin n) := insert c₁ B
  let g' : Fin n → F := fun i ↦
    if i = c₁ then -(∑ j ∈ B, g j * H ⟨1, by omega⟩ j) else if i ∈ B then g i else 0
  have hts : (t : Set (Fin n)) ⊆ E := by
    intro i hi
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, t] at hi
    rcases hi with rfl | hiB
    · exact Set.mem_insert _ _
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, B] at hiB
      obtain ⟨m, rfl⟩ := hiB
      exact Set.mem_insert_of_mem _ ⟨by dsimp only; omega, by dsimp only; have := m.2; omega⟩
  have hsum : ∑ i ∈ t, g' i • H.col i = 0 := by
    rw [Finset.sum_insert hc₁_not_B]
    have hB_sum : ∑ i ∈ B, g' i • H.col i = ∑ j ∈ B, g j • H.col j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j ≠ c₁ := fun h ↦ hc₁_not_B (h ▸ hj)
        simp [g', hne, hj]
    rw [hB_sum]
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Finset.sum_apply,
      Pi.zero_apply, g', ↓reduceIte]
    have hcol_c1 : H r c₁ = if r = ⟨1, by omega⟩ then 1 else 0 := by
      have hc1_eq : c₁ = Fin.castLE hbn.le (⟨1, by omega⟩ : Fin (b + 1)) := Fin.ext rfl
      rw [hc1_eq]
      exact hI r ⟨1, by omega⟩
    by_cases hr1 : r.1 = 1
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [hcol_c1, hr_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, neg_add_cancel]
    · have hne : r ≠ ⟨1, by omega⟩ := fun h ↦ hr1 (congrArg Fin.val h)
      rw [hcol_c1, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero, zero_add]
      exact hg_row_other r hr1
  rw [linearIndepOn_iff'] at hliE
  have hj₀_zero := hliE t g' hts hsum j₀ (Finset.mem_insert_of_mem hj₀_B)
  have hj₀_ne_c1 : j₀ ≠ c₁ := fun h ↦ hc₁_not_B (h ▸ hj₀_B)
  simp only [g', hj₀_ne_c1, ↓reduceIte, hj₀_B] at hj₀_zero
  exact hj₀_ne hj₀_zero

/-- **Theorem 4 key non-existence over `F₂` (`\label{thm:binary_to_ternary_optimality}`,
lines 418–423)**: for `1 < b` and `2 * b < n`, there exists no `[n, n - (b + 1)]` `(b, 1)`-code
over `ZMod 2`. -/
theorem not_exists_twoBurst_zmodTwo_of_two_mul_lt {b n : ℕ} (hb : 1 < b) (hn : 2 * b < n) :
    ¬ ∃ C : TauCeti.LinearCode (ZMod 2) (Fin n),
        Module.finrank (ZMod 2) C = n - (b + 1) ∧ IsTwoBurstRecoverable b 1 C := by
  rintro ⟨C, hdim, hrec⟩
  have h := three_le_card_of_isTwoBurstRecoverable hb hn hdim hrec
  rw [ZMod.card 2] at h
  omega

/-- **Theorem 4 full optimality statement (`\label{thm:binary_to_ternary_optimality}`,
lines 413–423)**: for `1 < b` and `b + 1 < n ≤ 3 * b`, Construction I achieves the minimum
possible finite-field cardinality among all `[n, n - (b + 1)]` `(b, 1)`-codes (`2` when `n ≤ 2 * b`,
`3` when `2 * b < n ≤ 3 * b`). -/
theorem constructionOne_min_field_size_of_le_three_mul {b n : ℕ} (hb : 1 < b) (hbn : b + 1 < n)
    (hn : n ≤ 3 * b) :
    let qMin : ℕ := if n ≤ 2 * b then 2 else 3
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (α : F),
        Fintype.card F = qMin ∧
        Module.finrank F (constructionOneCode b 1 n α) = n - (b + 1) ∧
        IsTwoBurstRecoverable b 1 (constructionOneCode b 1 n α)) ∧
      ∀ (F : Type*) [Field F] [Fintype F] (C : TauCeti.LinearCode F (Fin n)),
        Module.finrank F C = n - (b + 1) → IsTwoBurstRecoverable b 1 C →
        qMin ≤ Fintype.card F := by
  classical
  dsimp only
  constructor
  · by_cases hle : n ≤ 2 * b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcard : ceilDiv n b ≤ Nat.card (ZMod 2) := by
        rw [ceilDiv_eq_two (by omega) hle, Nat.card_zmod]
      obtain ⟨α, hα0, hord⟩ := exists_lt_orderOf_of_le_natCard (F := ZMod 2) hcard
      have hαinj := injOn_pow_Iio_of_lt_orderOf hord
      refine ⟨ZMod 2, inferInstance, inferInstance, α, ZMod.card 2,
        finrank_constructionOneCode le_rfl (by omega) (one_dvd b) hbn.le hα0 hαinj,
        isTwoBurstRecoverable_constructionOneCode le_rfl (by omega) (one_dvd b) hα0 hαinj⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hcard : ceilDiv n b ≤ Nat.card (ZMod 3) := by
        rw [ceilDiv_eq_three (by omega) hn, Nat.card_zmod]
      obtain ⟨α, hα0, hord⟩ := exists_lt_orderOf_of_le_natCard (F := ZMod 3) hcard
      have hαinj := injOn_pow_Iio_of_lt_orderOf hord
      refine ⟨ZMod 3, inferInstance, inferInstance, α, ZMod.card 3,
        finrank_constructionOneCode le_rfl (by omega) (one_dvd b) hbn.le hα0 hαinj,
        isTwoBurstRecoverable_constructionOneCode le_rfl (by omega) (one_dvd b) hα0 hαinj⟩
  · intro F _ _ C hdim hrec
    split_ifs with hle
    · exact Fintype.one_lt_card
    · exact three_le_card_of_isTwoBurstRecoverable hb (by omega) hdim hrec

/-- Binary `[3, 1]` repetition code over `ZMod 2` witnessing the `b = 1, n = 3` edge case omitted
from the statement of Theorem 4 (`extended_v1.tex`, line 415; proof line 418 notes `b > 1`). -/
def zmodTwoRepetitionThree : TauCeti.LinearCode (ZMod 2) (Fin 3) :=
  TauCeti.repetitionCode (ZMod 2) (Fin 3)

/-- Explicit unfolding equation for `zmodTwoRepetitionThree`. -/
theorem zmodTwoRepetitionThree_def :
    zmodTwoRepetitionThree = TauCeti.repetitionCode (ZMod 2) (Fin 3) := rfl

/-- Counterexample witnessing why `1 < b` is essential in Theorem 4: at `b = 1` and `n = 3`,
`(b + 1) < n ≤ 3 * b` holds, yet `zmodTwoRepetitionThree` is a binary `[3, 1]` `(1, 1)`-code over
a field of cardinality `2 < 3 = ceilDiv 3 1`. -/
theorem zmodTwoRepetitionThree_counterexample_thmFour :
    (1 + 1 < 3 ∧ 3 ≤ 3 * 1) ∧
      Fintype.card (ZMod 2) < ceilDiv 3 1 ∧
      Module.finrank (ZMod 2) zmodTwoRepetitionThree = 3 - (1 + 1) ∧
      IsTwoBurstRecoverable 1 1 zmodTwoRepetitionThree := by
  refine ⟨by decide, by rw [ZMod.card 2]; decide, ?_, ?_⟩
  · rw [zmodTwoRepetitionThree_def, TauCeti.finrank_repetitionCode]
  · intro E ⟨i₁, i₂, hsub⟩
    rw [isSubsetRecoverableFromCompl_iff_ker]
    intro c hc hcCompl
    have hc_rep : ∀ i j : Fin 3, c i = c j := fun i j ↦ by
      obtain ⟨a, ha⟩ := (TauCeti.mem_repetitionCode _ _).mp hc
      have hi := congrFun ha i
      have hj := congrFun ha j
      exact hi.symm.trans hj
    have hcard_E : E.ncard ≤ 2 := by
      have h1 : (burstSet 3 i₁ 1).ncard ≤ 1 := ncard_burstSet_one_le 3 i₁
      have h2 : (burstSet 3 i₂ 1).ncard ≤ 1 := ncard_burstSet_one_le 3 i₂
      calc E.ncard ≤ (burstSet 3 i₁ 1 ∪ burstSet 3 i₂ 1).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (burstSet 3 i₁ 1).ncard + (burstSet 3 i₂ 1).ncard := Set.ncard_union_le _ _
        _ ≤ 2 := by omega
    have hex : ∃ j : Fin 3, j ∉ E := by
      by_contra hnone
      push Not at hnone
      have hsub_all : (Set.univ : Set (Fin 3)) ⊆ E := fun j _ ↦ hnone j
      have h3 : (Set.univ : Set (Fin 3)).ncard ≤ E.ncard :=
        Set.ncard_le_ncard hsub_all (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_fin] at h3
      omega
    obtain ⟨j, hj⟩ := hex
    ext i
    exact (hc_rep i j).trans (hcCompl j hj)

end TheoremFour

/-! ### 2. Section IV: Binary construction `H_bin` and rate optimality for `(b + 1) < n < 3 * b` -/

section BinaryConstruction

/-- Ceiling base-2 logarithm `⌈log₂ m⌉`, modeled via `Nat.clog 2 m`. -/
def ceilLog2 (m : ℕ) : ℕ :=
  Nat.clog 2 m

/-- Explicit unfolding equation for `ceilLog2`. -/
theorem ceilLog2_def (m : ℕ) : ceilLog2 m = Nat.clog 2 m := rfl

@[simp]
theorem ceilLog2_one : ceilLog2 1 = 0 := by decide

@[simp]
theorem ceilLog2_two : ceilLog2 2 = 1 := by decide

@[simp]
theorem ceilLog2_three : ceilLog2 3 = 2 := by decide

/-- `m ≤ 2 ^ ceilLog2 m` for all `m : ℕ`. -/
theorem le_two_pow_ceilLog2 (m : ℕ) : m ≤ 2 ^ ceilLog2 m :=
  Nat.le_pow_clog (by decide : 1 < 2) m

/-- For `1 < m`, `2 ^ (ceilLog2 m - 1) < m`. -/
theorem two_pow_ceilLog2_sub_one_lt {m : ℕ} (hm : 1 < m) :
    2 ^ (ceilLog2 m - 1) < m := by
  have hpos : 0 < ceilLog2 m := Nat.clog_pos (by decide : 1 < 2) hm
  have hlt : ceilLog2 m - 1 < ceilLog2 m := by omega
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt

/-- Canonical `s`-bit binary tuple in `Fin s → ZMod 2` representing a natural number `j`
(`t`-th coordinate is bit `t` of `j`). -/
def binaryTuple (s j : ℕ) : Fin s → ZMod 2 :=
  fun t ↦ if j.testBit t.1 then 1 else 0

/-- Explicit unfolding equation for `binaryTuple`. -/
theorem binaryTuple_def (s j : ℕ) :
    binaryTuple s j = fun t : Fin s ↦ if j.testBit t.1 then 1 else 0 := rfl

@[simp, grind =]
theorem binaryTuple_apply (s j : ℕ) (t : Fin s) :
    binaryTuple s j t = if j.testBit t.1 then 1 else 0 := rfl

@[simp]
theorem binaryTuple_zero (s : ℕ) : binaryTuple s 0 = 0 := by
  ext t; simp

/-- `j ↦ binaryTuple s j` is injective on `Set.Iio (2 ^ s)`. -/
theorem injOn_binaryTuple_Iio (s : ℕ) :
    Set.InjOn (binaryTuple s) (Set.Iio (2 ^ s)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Set.mem_Iio] at hj₁ hj₂
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < s
  · have hbit := congrFun heq ⟨k, hk⟩
    simp only [binaryTuple_apply] at hbit
    by_cases hb1 : j₁.testBit k <;> by_cases hb2 : j₂.testBit k <;>
      simp [hb1, hb2] at hbit ⊢
  · have hle : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj₁ hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj₂ hle)]

/-- Parity-check matrix `H_bin` of the binary construction (Section IV, line 425), obtained by
replacing each block index `j = c / b₁` in the bottom `b₂` rows of Construction I by its
`ceilLog2 (ceilDiv n b₁)`-bit binary tuple. -/
def binaryConstructionParityCheck (b₁ b₂ n : ℕ) :
    Matrix (Fin (b₁ + b₂ * ceilLog2 (ceilDiv n b₁))) (Fin n) (ZMod 2) :=
  let s := ceilLog2 (ceilDiv n b₁)
  Matrix.of fun r c ↦
    if hlt : r.1 < b₁ then
      if r.1 = c.1 % b₁ then 1 else 0
    else
      if (r.1 - b₁) / s = (c.1 % b₁) % b₂ then
        binaryTuple s (c.1 / b₁) ⟨(r.1 - b₁) % s, Nat.mod_lt _ (by
          by_contra hs0
          have hs_eq : s = 0 := by omega
          have hr2 := r.2
          change r.1 < b₁ + b₂ * s at hr2
          rw [hs_eq, Nat.mul_zero, add_zero] at hr2
          omega)⟩
      else 0

/-- Explicit unfolding equation for `binaryConstructionParityCheck`. -/
theorem binaryConstructionParityCheck_def (b₁ b₂ n : ℕ) :
    binaryConstructionParityCheck b₁ b₂ n =
      let s := ceilLog2 (ceilDiv n b₁)
      Matrix.of fun r c ↦
        if hlt : r.1 < b₁ then
          if r.1 = c.1 % b₁ then 1 else 0
        else
          if (r.1 - b₁) / s = (c.1 % b₁) % b₂ then
            binaryTuple s (c.1 / b₁) ⟨(r.1 - b₁) % s, Nat.mod_lt _ (by
              by_contra hs0
              have hs_eq : s = 0 := by omega
              have hr2 := r.2
              change r.1 < b₁ + b₂ * s at hr2
              rw [hs_eq, Nat.mul_zero, add_zero] at hr2
              omega)⟩
          else 0 := rfl

@[simp, grind =]
theorem binaryConstructionParityCheck_apply_lt (b₁ b₂ n : ℕ)
    {r : Fin (b₁ + b₂ * ceilLog2 (ceilDiv n b₁))} (hr : r.1 < b₁) (c : Fin n) :
    binaryConstructionParityCheck b₁ b₂ n r c = if r.1 = c.1 % b₁ then 1 else 0 := by
  rw [binaryConstructionParityCheck_def]
  simp [hr]

@[simp, grind =]
theorem binaryConstructionParityCheck_apply_ge (b₁ b₂ n : ℕ)
    {r : Fin (b₁ + b₂ * ceilLog2 (ceilDiv n b₁))} (hr : b₁ ≤ r.1) (c : Fin n) :
    binaryConstructionParityCheck b₁ b₂ n r c =
      let s := ceilLog2 (ceilDiv n b₁)
      if (r.1 - b₁) / s = (c.1 % b₁) % b₂ then
        binaryTuple s (c.1 / b₁) ⟨(r.1 - b₁) % s, Nat.mod_lt _ (by
          by_contra hs0
          have hs_eq : s = 0 := by omega
          have hr2 := r.2
          change r.1 < b₁ + b₂ * s at hr2
          rw [hs_eq, Nat.mul_zero, add_zero] at hr2
          omega)⟩
      else 0 := by
  rw [binaryConstructionParityCheck_def]
  simp [show ¬ r.1 < b₁ by omega]

/-- The binary linear block code checked by `binaryConstructionParityCheck b₁ b₂ n`. -/
def binaryConstructionCode (b₁ b₂ n : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin n) :=
  (binaryConstructionParityCheck b₁ b₂ n).checkedBy

/-- Explicit unfolding equation for `binaryConstructionCode`. -/
theorem binaryConstructionCode_def (b₁ b₂ n : ℕ) :
    binaryConstructionCode b₁ b₂ n = (binaryConstructionParityCheck b₁ b₂ n).checkedBy := rfl

/-- Verification of the concrete binary `[8, 3]` example
(`b₁ = 3, b₂ = 1, n = 8`, lines 427–436). -/
theorem binaryConstructionParityCheck_example :
    binaryConstructionParityCheck 3 1 8 =
      Matrix.of
        ![![1, 0, 0, 1, 0, 0, 1, 0],
          ![0, 1, 0, 0, 1, 0, 0, 1],
          ![0, 0, 1, 0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 1, 1, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, 1]] := by
  ext ⟨rv, hrv⟩ ⟨cv, hcv⟩
  have h5 : 3 + 1 * ceilLog2 (ceilDiv 8 3) = 5 := by decide
  have hrv5 : rv < 5 := by omega
  have hrow_ge : ∀ (r : Fin (3 + 1 * ceilLog2 (ceilDiv 8 3))) (hr : 3 ≤ r.1) (c : Fin 8),
      binaryConstructionParityCheck 3 1 8 r c =
        if (r.1 - 3) / 2 = (c.1 % 3) % 1 then
          if (c.1 / 3).testBit ((r.1 - 3) % 2) then 1 else 0
        else 0 := fun r hr c ↦ by
    rw [binaryConstructionParityCheck_apply_ge 3 1 8 hr c]; rfl
  by_cases hlt3 : rv < 3
  · rw [binaryConstructionParityCheck_apply_lt 3 1 8 hlt3]
    change (if rv = cv % 3 then (1 : ZMod 2) else 0) =
      Matrix.of
        ![![1, 0, 0, 1, 0, 0, 1, 0],
          ![0, 1, 0, 0, 1, 0, 0, 1],
          ![0, 0, 1, 0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 1, 1, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, 1]] ⟨rv, hrv5⟩ ⟨cv, hcv⟩
    interval_cases rv <;> interval_cases cv <;> decide +revert
  · have hge3 : 3 ≤ rv := by omega
    rw [hrow_ge ⟨rv, hrv⟩ hge3]
    change (if (rv - 3) / 2 = (cv % 3) % 1 then
        if (cv / 3).testBit ((rv - 3) % 2) then (1 : ZMod 2) else 0
      else 0) =
      Matrix.of
        ![![1, 0, 0, 1, 0, 0, 1, 0],
          ![0, 1, 0, 0, 1, 0, 0, 1],
          ![0, 0, 1, 0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 1, 1, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, 1]] ⟨rv, hrv5⟩ ⟨cv, hcv⟩
    interval_cases rv <;> interval_cases cv <;> decide +revert

section BinaryConstructionMaster

private lemma binaryConstruction_col_apply_eq_zero_of_ne {b₁ b₂ n : ℕ} {c : Fin n}
    {r : Fin (b₁ + b₂ * ceilLog2 (ceilDiv n b₁))}
    (h1 : r.1 ≠ c.1 % b₁)
    (h2 : ∀ t < ceilLog2 (ceilDiv n b₁),
      r.1 ≠ b₁ + ((c.1 % b₁) % b₂) * ceilLog2 (ceilDiv n b₁) + t) :
    (binaryConstructionParityCheck b₁ b₂ n).col c r = 0 := by
  rw [Matrix.col_apply]
  by_cases hr : r.1 < b₁
  · rw [binaryConstructionParityCheck_apply_lt b₁ b₂ n hr c]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h h1
  · have hr_ge : b₁ ≤ r.1 := by omega
    rw [binaryConstructionParityCheck_apply_ge b₁ b₂ n hr_ge c]
    dsimp only
    have hr2 : r.1 < b₁ + b₂ * ceilLog2 (ceilDiv n b₁) := r.2
    have hs_pos : 0 < ceilLog2 (ceilDiv n b₁) := by
      by_contra hs0
      have hs_eq : ceilLog2 (ceilDiv n b₁) = 0 := by omega
      simp only [hs_eq, Nat.mul_zero, add_zero] at hr2
      omega
    refine ite_eq_right_iff.mpr fun hq ↦
      absurd ?_ (h2 ((r.1 - b₁) % ceilLog2 (ceilDiv n b₁)) (Nat.mod_lt _ hs_pos))
    have hdiv := Nat.div_add_mod (r.1 - b₁) (ceilLog2 (ceilDiv n b₁))
    rw [hq, Nat.mul_comm] at hdiv
    omega

private lemma binaryConstruction_linearIndepOn_pair_same_mod {b₁ b₂ n : ℕ}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂)
    (hmod : c₁.1 % b₁ = c₂.1 % b₁) :
    LinearIndepOn (ZMod 2) (binaryConstructionParityCheck b₁ b₂ n).col {c₁, c₂} := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  let s := ceilLog2 (ceilDiv n b₁)
  let rem := c₁.1 % b₁
  have hrem_lt : rem < b₁ := Nat.mod_lt c₁.1 hb₁
  have hmod2 : c₂.1 % b₁ = rem := hmod.symm
  have hdiv_ne : c₁.1 / b₁ ≠ c₂.1 / b₁ := by
    intro hd
    apply hne
    apply Fin.ext
    calc c₁.1 = b₁ * (c₁.1 / b₁) + c₁.1 % b₁ := (Nat.div_add_mod c₁.1 b₁).symm
      _ = b₁ * (c₂.1 / b₁) + c₂.1 % b₁ := by rw [hd, hmod]
      _ = c₂.1 := Nat.div_add_mod c₂.1 b₁
  have hj1_lt : c₁.1 / b₁ < 2 ^ s :=
    lt_of_lt_of_le (lt_ceilDiv_of_lt c₁.2 hb₁) (le_two_pow_ceilLog2 _)
  have hj2_lt : c₂.1 / b₁ < 2 ^ s :=
    lt_of_lt_of_le (lt_ceilDiv_of_lt c₂.2 hb₁) (le_two_pow_ceilLog2 _)
  have hbt_ne : binaryTuple s (c₁.1 / b₁) ≠ binaryTuple s (c₂.1 / b₁) :=
    fun heq ↦ hdiv_ne (injOn_binaryTuple_Iio s hj1_lt hj2_lt heq)
  have hex_t : ∃ t : Fin s, binaryTuple s (c₁.1 / b₁) t ≠ binaryTuple s (c₂.1 / b₁) t := by
    by_contra hall
    push Not at hall
    exact hbt_ne (funext hall)
  obtain ⟨t, ht_ne⟩ := hex_t
  let q := rem % b₂
  have hq_lt : q < b₂ := Nat.mod_lt rem hb₂
  have hr2_lt : b₁ + (q * s + t.1) < b₁ + b₂ * s := by
    have hmul : q * s + t.1 < b₂ * s := by
      calc q * s + t.1 < q * s + s := Nat.add_lt_add_left t.2 _
        _ = (q + 1) * s := by ring
        _ ≤ b₂ * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hq_lt)
    omega
  let r₁ : Fin (b₁ + b₂ * s) := ⟨rem, by omega⟩
  let r₂ : Fin (b₁ + b₂ * s) := ⟨b₁ + (q * s + t.1), hr2_lt⟩
  have hr₁_c1 : binaryConstructionParityCheck b₁ b₂ n r₁ c₁ = 1 := by
    rw [binaryConstructionParityCheck_apply_lt b₁ b₂ n hrem_lt c₁]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hr₁_c2 : binaryConstructionParityCheck b₁ b₂ n r₁ c₂ = 1 := by
    rw [binaryConstructionParityCheck_apply_lt b₁ b₂ n hrem_lt c₂]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hmod2.symm h
  have hr₂_ge : b₁ ≤ r₂.1 := Nat.le_add_right b₁ _
  have hr₂_div : (r₂.1 - b₁) / s = q := by
    have heq : r₂.1 - b₁ = t.1 + q * s := by dsimp only [r₂]; omega
    rw [heq, Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le t.1) t.2),
      Nat.div_eq_of_lt t.2, zero_add]
  have hr₂_mod : (r₂.1 - b₁) % s = t.1 := by
    have heq : r₂.1 - b₁ = t.1 + q * s := by dsimp only [r₂]; omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  have hr₂_c1 : binaryConstructionParityCheck b₁ b₂ n r₂ c₁ = binaryTuple s (c₁.1 / b₁) t := by
    rw [binaryConstructionParityCheck_apply_ge b₁ b₂ n hr₂_ge c₁]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr₂_div h]
    congr 1
    exact Fin.ext hr₂_mod
  have hr₂_c2 : binaryConstructionParityCheck b₁ b₂ n r₂ c₂ = binaryTuple s (c₂.1 / b₁) t := by
    rw [binaryConstructionParityCheck_apply_ge b₁ b₂ n hr₂_ge c₂]
    dsimp only
    have hq2 : (r₂.1 - b₁) / s = (c₂.1 % b₁) % b₂ := by rw [hr₂_div, hmod2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hq2 h]
    congr 1
    exact Fin.ext hr₂_mod
  rw [linearIndepOn_iff']
  intro u g hus hsum k hku
  classical
  let g' : Fin n → ZMod 2 := fun x ↦ if x ∈ u then g x else 0
  have hsub : u ⊆ ({c₁, c₂} : Finset (Fin n)) := fun x hx ↦ by simpa using hus hx
  have hsum' :
      g' c₁ • (binaryConstructionParityCheck b₁ b₂ n).col c₁ +
        g' c₂ • (binaryConstructionParityCheck b₁ b₂ n).col c₂ = 0 := by
    calc g' c₁ • (binaryConstructionParityCheck b₁ b₂ n).col c₁ +
          g' c₂ • (binaryConstructionParityCheck b₁ b₂ n).col c₂
        = ∑ x ∈ ({c₁, c₂} : Finset (Fin n)),
            g' x • (binaryConstructionParityCheck b₁ b₂ n).col x :=
          (Finset.sum_pair
            (f := fun x ↦ g' x • (binaryConstructionParityCheck b₁ b₂ n).col x) hne).symm
      _ = ∑ x ∈ u, g' x • (binaryConstructionParityCheck b₁ b₂ n).col x :=
          (Finset.sum_subset hsub fun x _ hxu ↦ by simp [g', hxu]).symm
      _ = ∑ x ∈ u, g x • (binaryConstructionParityCheck b₁ b₂ n).col x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [g', hx]
      _ = 0 := hsum
  have heq_r1 : g' c₁ + g' c₂ = 0 := by
    have h0 := congrFun hsum' r₁
    simpa [hr₁_c1, hr₁_c2] using h0
  have heq_r2 :
      g' c₁ * (binaryConstructionParityCheck b₁ b₂ n r₂ c₁ -
        binaryConstructionParityCheck b₁ b₂ n r₂ c₂) = 0 := by
    have h0 := congrFun hsum' r₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at h0
    linear_combination h0 - binaryConstructionParityCheck b₁ b₂ n r₂ c₂ * heq_r1
  have hc2_eq : g' c₂ = -g' c₁ := eq_neg_of_add_eq_zero_right heq_r1
  have hg1 : g' c₁ = 0 :=
    (mul_eq_zero.mp heq_r2).resolve_right (sub_ne_zero.mpr (hr₂_c1 ▸ hr₂_c2 ▸ ht_ne))
  have hg2 : g' c₂ = 0 := by rw [hc2_eq, hg1, neg_zero]
  have hmem : k = c₁ ∨ k = c₂ := by simpa using hus hku
  rcases hmem with rfl | rfl
  · simpa [g', hku] using hg1
  · simpa [g', hku] using hg2

end BinaryConstructionMaster

/-- **Master column linear-independence lemma for `binaryConstructionParityCheck`**:
if `I` has pairwise distinct residues modulo `b₁` and `J` has pairwise distinct residues modulo
`b₂`, with `1 ≤ b₂ ≤ b₁` and `b₂ ∣ b₁`, then the columns of `binaryConstructionParityCheck b₁ b₂ n`
indexed by `I ∪ J` are linearly independent. -/
theorem linearIndepOn_col_binaryConstructionParityCheck_union {b₁ b₂ n : ℕ}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁)
    {I J : Set (Fin n)} (hI : Set.InjOn (fun c : Fin n ↦ c.1 % b₁) I)
    (hJ : Set.InjOn (fun c : Fin n ↦ c.1 % b₂) J) :
    LinearIndepOn (ZMod 2) (binaryConstructionParityCheck b₁ b₂ n).col (I ∪ J) := by
  classical
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  let sLen := ceilLog2 (ceilDiv n b₁)
  rw [linearIndepOn_iff']
  intro t g hts hsum k hkt
  let ts : ℕ → Finset (Fin n) := fun s ↦ t.filter fun u ↦ u.1 % b₁ = s
  let vs : ℕ → Fin (b₁ + b₂ * sLen) → ZMod 2 :=
    fun s ↦ ∑ u ∈ ts s, g u • (binaryConstructionParityCheck b₁ b₂ n).col u
  have hpart : ∑ s ∈ Finset.range b₁, vs s = 0 := by
    rw [← hsum]
    have hdisj : (Finset.range b₁ : Set ℕ).PairwiseDisjoint ts := fun s₁ _ s₂ _ hne ↦
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, ts]
    exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨u.1 % b₁, Nat.mod_lt u.1 hb₁, hu, rfl⟩⟩
  have hvs_r1 : ∀ (s : ℕ) (hs : s < b₁), vs s ⟨s, by omega⟩ = 0 := by
    intro s hs
    let r₁ : Fin (b₁ + b₂ * sLen) := ⟨s, by omega⟩
    have h0 : (∑ s' ∈ Finset.range b₁, vs s') r₁ = 0 := by rw [hpart]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single s] at h0
    · exact h0
    · intro s' _ hs'
      dsimp only [vs]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
      rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        binaryConstructionParityCheck_apply_lt b₁ b₂ n hs u]
      have hne : r₁.1 ≠ u.1 % b₁ := by simp [r₁, hu_mod, Ne.symm hs']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hns; exfalso; exact hns (Finset.mem_range.mpr hs)
  have hmod_b2 : ∀ {u₁ u₂ : Fin n}, u₁.1 % b₁ = u₂.1 % b₁ → u₁.1 % b₂ = u₂.1 % b₂ := by
    intro u₁ u₂ heq
    rw [← Nat.mod_mod_of_dvd u₁.1 hdvd, heq, Nat.mod_mod_of_dvd u₂.1 hdvd]
  have hts_no_J : ∀ (s : ℕ) (hs : s < b₁), (∀ u ∈ ts s, u ∉ J) →
      (∀ u ∈ ts s, g u = 0) ∧ vs s = 0 := by
    intro s hs hnoJ
    have hsub_I : ∀ u ∈ ts s, u ∈ I := fun u hu ↦
      (hts (Finset.mem_filter.mp hu).1).resolve_right (hnoJ u hu)
    have hle1 : (ts s).card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦
      hI (hsub_I u₁ hu₁) (hsub_I u₂ hu₂)
        ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
    have hgu : ∀ u ∈ ts s, g u = 0 := fun u hu ↦ by
      have hts_eq : ts s = {u} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx ↦ Finset.card_le_one.mp hle1 x hx u hu⟩
      have hr1 := hvs_r1 s hs
      dsimp only [vs] at hr1
      rw [hts_eq, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        binaryConstructionParityCheck_apply_lt b₁ b₂ n hs u] at hr1
      have hu_mod : u.1 % b₁ = s := (Finset.mem_filter.mp hu).2
      simpa [hu_mod] using hr1
    refine ⟨hgu, ?_⟩
    simp only [vs]
    exact Finset.sum_eq_zero fun u hu ↦ by rw [hgu u hu, zero_smul]
  have hts_all_zero : ∀ (s : ℕ) (hs : s < b₁), ∀ u ∈ ts s, g u = 0 := by
    intro s hs
    by_cases hexJ : ∃ u₂ ∈ ts s, u₂ ∈ J
    · obtain ⟨u₂, hu₂_ts, hu₂_J⟩ := hexJ
      have hu₂_mod : u₂.1 % b₁ = s := (Finset.mem_filter.mp hu₂_ts).2
      have hvs_r2 : ∀ (tIdx : ℕ) (htIdx : tIdx < sLen),
          vs s ⟨b₁ + (s % b₂) * sLen + tIdx, by
            have hq_lt : s % b₂ < b₂ := Nat.mod_lt s hb₂
            have hmul : (s % b₂) * sLen + tIdx < b₂ * sLen := by
              calc (s % b₂) * sLen + tIdx < (s % b₂) * sLen + sLen :=
                    Nat.add_lt_add_left htIdx _
                _ = (s % b₂ + 1) * sLen := by ring
                _ ≤ b₂ * sLen := Nat.mul_le_mul_right sLen (Nat.succ_le_of_lt hq_lt)
            omega⟩ = 0 := by
        intro tIdx htIdx
        let r₂ : Fin (b₁ + b₂ * sLen) := ⟨b₁ + (s % b₂) * sLen + tIdx, by
          have hq_lt : s % b₂ < b₂ := Nat.mod_lt s hb₂
          have hmul : (s % b₂) * sLen + tIdx < b₂ * sLen := by
            calc (s % b₂) * sLen + tIdx < (s % b₂) * sLen + sLen :=
                  Nat.add_lt_add_left htIdx _
              _ = (s % b₂ + 1) * sLen := by ring
              _ ≤ b₂ * sLen := Nat.mul_le_mul_right sLen (Nat.succ_le_of_lt hq_lt)
          omega⟩
        have h0 : (∑ s' ∈ Finset.range b₁, vs s') r₂ = 0 := by rw [hpart]; rfl
        rw [Finset.sum_apply, Finset.sum_eq_single s] at h0
        · exact h0
        · intro s' hs'_range hs'
          have hs'_lt : s' < b₁ := Finset.mem_range.mp hs'_range
          by_cases hmod_s : s' % b₂ = s % b₂
          · have hnoJ' : ∀ u ∈ ts s', u ∉ J := fun u hu huJ ↦ by
              have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
              have hmod2 : u.1 % b₂ = u₂.1 % b₂ := by
                rw [← Nat.mod_mod_of_dvd u.1 hdvd, ← Nat.mod_mod_of_dvd u₂.1 hdvd,
                  hu_mod, hu₂_mod, hmod_s]
              have heq := hJ huJ hu₂_J hmod2
              exact hs' (hu_mod.symm.trans (heq ▸ hu₂_mod))
            rw [(hts_no_J s' hs'_lt hnoJ').2, Pi.zero_apply]
          · dsimp only [vs]
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
            have hne1 : r₂.1 ≠ u.1 % b₁ := by
              have := Nat.mod_lt u.1 hb₁; dsimp only [r₂]; omega
            have hne2 : ∀ t' < sLen,
                r₂.1 ≠ b₁ + ((u.1 % b₁) % b₂) * sLen + t' := by
              intro t' ht' heq
              have hmod_eq : (s % b₂) * sLen + tIdx = (s' % b₂) * sLen + t' := by
                dsimp only [r₂] at heq; rw [hu_mod] at heq; omega
              have hdiv_eq := congrArg (· / sLen) hmod_eq
              have hsPos : 0 < sLen := lt_of_le_of_lt (Nat.zero_le tIdx) htIdx
              rw [Nat.add_comm _ tIdx, Nat.add_mul_div_right _ _ hsPos, Nat.div_eq_of_lt htIdx,
                zero_add, Nat.add_comm _ t', Nat.add_mul_div_right _ _ hsPos,
                Nat.div_eq_of_lt ht', zero_add] at hdiv_eq
              exact hmod_s hdiv_eq.symm
            rw [Pi.smul_apply, smul_eq_mul,
              binaryConstruction_col_apply_eq_zero_of_ne hne1 hne2, mul_zero]
        · intro hns; exfalso; exact hns (Finset.mem_range.mpr hs)
      by_cases hsubJ : ∀ u ∈ ts s, u = u₂
      · intro u hu
        rw [hsubJ u hu]
        have hts_eq : ts s = {u₂} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₂_ts, hsubJ⟩
        have hr1 := hvs_r1 s hs
        dsimp only [vs] at hr1
        rw [hts_eq, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          binaryConstructionParityCheck_apply_lt b₁ b₂ n hs u₂] at hr1
        simpa [hu₂_mod] using hr1
      · push Not at hsubJ
        obtain ⟨u₁, hu₁_ts, hu₁_ne⟩ := hsubJ
        have hu₁_mod : u₁.1 % b₁ = s := (Finset.mem_filter.mp hu₁_ts).2
        have hu₁_notJ : u₁ ∉ J := fun h1J ↦ hu₁_ne <|
          hJ h1J hu₂_J (hmod_b2 (hu₁_mod.trans hu₂_mod.symm))
        have hu₁_I : u₁ ∈ I := (hts (Finset.mem_filter.mp hu₁_ts).1).resolve_right hu₁_notJ
        have hts_eq : ts s = {u₁, u₂} := by
          ext u
          refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
          · have hu_mod : u.1 % b₁ = s := (Finset.mem_filter.mp hu).2
            rcases hts (Finset.mem_filter.mp hu).1 with huI | huJ
            · rw [hI huI hu₁_I (hu_mod.trans hu₁_mod.symm)]
              exact Finset.mem_insert_self u₁ {u₂}
            · rw [hJ huJ hu₂_J (hmod_b2 (hu_mod.trans hu₂_mod.symm))]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
          · rcases Finset.mem_insert.mp hu with rfl | hu2
            · exact hu₁_ts
            · rw [Finset.mem_singleton.mp hu2]; exact hu₂_ts
        have hpair :
            g u₁ • (binaryConstructionParityCheck b₁ b₂ n).col u₁ +
              g u₂ • (binaryConstructionParityCheck b₁ b₂ n).col u₂ = 0 := by
          ext r
          by_cases hr1 : r.1 = s
          · have hr_eq : r = ⟨s, by omega⟩ := Fin.ext hr1
            have hr1' := hvs_r1 s hs
            simp only [vs, hts_eq, Finset.sum_pair hu₁_ne] at hr1'
            simpa [hr_eq] using hr1'
          · by_cases hr2 : ∃ tIdx < sLen, r.1 = b₁ + (s % b₂) * sLen + tIdx
            · obtain ⟨tIdx, htIdx, hr2_eq⟩ := hr2
              have hr_eq : r = ⟨b₁ + (s % b₂) * sLen + tIdx, by
                have hq_lt : s % b₂ < b₂ := Nat.mod_lt s hb₂
                have hmul : (s % b₂) * sLen + tIdx < b₂ * sLen := by
                  calc (s % b₂) * sLen + tIdx < (s % b₂) * sLen + sLen :=
                        Nat.add_lt_add_left htIdx _
                    _ = (s % b₂ + 1) * sLen := by ring
                    _ ≤ b₂ * sLen := Nat.mul_le_mul_right sLen (Nat.succ_le_of_lt hq_lt)
                omega⟩ := Fin.ext hr2_eq
              have hr2' := hvs_r2 tIdx htIdx
              simp only [vs, hts_eq, Finset.sum_pair hu₁_ne] at hr2'
              simpa [hr_eq] using hr2'
            · push Not at hr2
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              rw [binaryConstruction_col_apply_eq_zero_of_ne
                  (by rw [hu₁_mod]; exact hr1) (fun t' ht' ↦ by rw [hu₁_mod]; exact hr2 t' ht'),
                binaryConstruction_col_apply_eq_zero_of_ne
                  (by rw [hu₂_mod]; exact hr1) (fun t' ht' ↦ by rw [hu₂_mod]; exact hr2 t' ht'),
                mul_zero, mul_zero, add_zero]
        have hli := binaryConstruction_linearIndepOn_pair_same_mod hb₂ hb₂₁
          hu₁_ne (hu₁_mod.trans hu₂_mod.symm)
        rw [linearIndepOn_iff'] at hli
        have h0 : ∀ u ∈ ({u₁, u₂} : Finset (Fin n)), g u = 0 := fun u hu ↦
          hli {u₁, u₂} g (by simp) (by rwa [Finset.sum_pair hu₁_ne]) u hu
        intro u hu
        rw [hts_eq] at hu
        exact h0 u hu
    · push Not at hexJ
      exact (hts_no_J s hs hexJ).1
  exact hts_all_zero (k.1 % b₁) (Nat.mod_lt k.1 hb₁) k (Finset.mem_filter.mpr ⟨hkt, rfl⟩)

/-- **Binary construction two-burst recoverability** (Section IV, line 425): whenever
`1 ≤ b₂ ≤ b₁` and `b₂ ∣ b₁`, `binaryConstructionCode b₁ b₂ n` is a binary `(b₁, b₂)`-code. -/
theorem isTwoBurstRecoverable_binaryConstructionCode {b₁ b₂ n : ℕ}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) :
    IsTwoBurstRecoverable b₁ b₂ (binaryConstructionCode b₁ b₂ n) := by
  rintro E ⟨i₁, i₂, hsub⟩
  rw [binaryConstructionCode_def, isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  exact (linearIndepOn_col_binaryConstructionParityCheck_union hb₂ hb₂₁ hdvd
    (injOn_mod_burstSet (n := n) (i₀ := i₁) (b := b₁))
    (injOn_mod_burstSet (n := n) (i₀ := i₂) (b := b₂))).mono hsub

/-- **Dimension lower bound for `binaryConstructionCode b₁ b₂ n`**: when
`b₁ + b₂ * ceilLog2 (ceilDiv n b₁) ≤ n`, `binaryConstructionCode b₁ b₂ n` has dimension at least
`n - (b₁ + b₂ * ceilLog2 (ceilDiv n b₁))`. -/
theorem sub_le_finrank_binaryConstructionCode (b₁ b₂ n : ℕ) :
    n - (b₁ + b₂ * ceilLog2 (ceilDiv n b₁)) ≤
      Module.finrank (ZMod 2) (binaryConstructionCode b₁ b₂ n) := by
  rw [binaryConstructionCode_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  have hrank : (binaryConstructionParityCheck b₁ b₂ n).rank ≤
      b₁ + b₂ * ceilLog2 (ceilDiv n b₁) := by
    simpa using (binaryConstructionParityCheck b₁ b₂ n).rank_le_height
  omega

/-- **Exact row rank of `binaryConstructionParityCheck b₁ b₂ n`**: when `1 ≤ b₂ ≤ b₁`, `b₂ ∣ b₁`,
`b₁ ≤ n`, and either `ceilLog2 (ceilDiv n b₁) = 0` or
`b₁ * 2 ^ (ceilLog2 (ceilDiv n b₁) - 1) + b₂ ≤ n`, `binaryConstructionParityCheck b₁ b₂ n` has full
row rank `b₁ + b₂ * ceilLog2 (ceilDiv n b₁)`. -/
theorem rank_binaryConstructionParityCheck {b₁ b₂ n : ℕ} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁)
    (hb₁n : b₁ ≤ n)
    (hfull : ceilLog2 (ceilDiv n b₁) = 0 ∨
      b₁ * 2 ^ (ceilLog2 (ceilDiv n b₁) - 1) + b₂ ≤ n) :
    (binaryConstructionParityCheck b₁ b₂ n).rank =
      b₁ + b₂ * ceilLog2 (ceilDiv n b₁) := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  set s := ceilLog2 (ceilDiv n b₁)
  have hle : (binaryConstructionParityCheck b₁ b₂ n).rank ≤ b₁ + b₂ * s := by
    simpa using (binaryConstructionParityCheck b₁ b₂ n).rank_le_height
  suffices hspan : ⊤ ≤ Submodule.span (ZMod 2)
      (Set.range (binaryConstructionParityCheck b₁ b₂ n)ᵀ.row) by
    have hge : b₁ + b₂ * s ≤ (binaryConstructionParityCheck b₁ b₂ n).rank := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row,
        top_le_iff.mp hspan, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact le_antisymm hle hge
  have hcol_mem : ∀ c : Fin n,
      (binaryConstructionParityCheck b₁ b₂ n).col c ∈
        Submodule.span (ZMod 2) (Set.range (binaryConstructionParityCheck b₁ b₂ n)ᵀ.row) :=
    fun c ↦ Submodule.subset_span ⟨c, rfl⟩
  have hsingle_lt : ∀ (r : Fin (b₁ + b₂ * s)) (hr : r.1 < b₁),
      (Pi.single r (1 : ZMod 2)) ∈
        Submodule.span (ZMod 2) (Set.range (binaryConstructionParityCheck b₁ b₂ n)ᵀ.row) := by
    intro r hr
    let c₀ : Fin n := ⟨r.1, lt_of_lt_of_le hr hb₁n⟩
    have hcol_eq : (binaryConstructionParityCheck b₁ b₂ n).col c₀ = Pi.single r (1 : ZMod 2) := by
      ext row
      rw [Matrix.col_apply, Pi.single_apply]
      by_cases hrow : row.1 < b₁
      · rw [binaryConstructionParityCheck_apply_lt b₁ b₂ n hrow c₀]
        have hmod : c₀.1 % b₁ = r.1 := Nat.mod_eq_of_lt hr
        rw [hmod]
        by_cases heq : r = row
        · subst heq; simp
        · have hne : row.1 ≠ r.1 := fun h ↦ heq (Fin.ext h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm heq)]
      · rw [binaryConstructionParityCheck_apply_ge b₁ b₂ n (by omega) c₀]
        dsimp only
        have hdiv0 : c₀.1 / b₁ = 0 := Nat.div_eq_of_lt hr
        have hne : row ≠ r := fun h ↦ hrow (h ▸ hr)
        rw [hdiv0, binaryTuple_zero, Pi.zero_apply, ite_self,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rw [← hcol_eq]
    exact hcol_mem c₀
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  have hsingle_smul : Pi.single r (v r) = v r • Pi.single r (1 : ZMod 2) := by
    ext i; simp [Pi.single_apply]
  rw [hsingle_smul]
  refine Submodule.smul_mem _ (v r) ?_
  by_cases hr : r.1 < b₁
  · exact hsingle_lt r hr
  · have hr_ge : b₁ ≤ r.1 := by omega
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      have hr2 : r.1 < b₁ + b₂ * s := r.2
      have hsum0 : b₁ + b₂ * s = b₁ := by rw [hs_eq, Nat.mul_zero, add_zero]
      omega
    have hfull' : b₁ * 2 ^ (s - 1) + b₂ ≤ n := hfull.resolve_left (by omega)
    let q := (r.1 - b₁) / s
    let t := (r.1 - b₁) % s
    have hq_lt : q < b₂ := (Nat.div_lt_iff_lt_mul hs_pos).mpr (by
      have hr2 : r.1 < b₁ + b₂ * s := r.2
      omega)
    have ht_lt : t < s := Nat.mod_lt _ hs_pos
    have hpow_le : 2 ^ t ≤ 2 ^ (s - 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hc_lt : b₁ * 2 ^ t + q < n := by
      have hmul : b₁ * 2 ^ t ≤ b₁ * 2 ^ (s - 1) := Nat.mul_le_mul_left b₁ hpow_le
      omega
    let c : Fin n := ⟨b₁ * 2 ^ t + q, hc_lt⟩
    let r₀ : Fin (b₁ + b₂ * s) :=
      ⟨q, lt_of_lt_of_le (lt_of_lt_of_le hq_lt hb₂₁) (Nat.le_add_right _ _)⟩
    have hcol_c : (binaryConstructionParityCheck b₁ b₂ n).col c =
        Pi.single r₀ (1 : ZMod 2) + Pi.single r (1 : ZMod 2) := by
      ext row
      rw [Matrix.col_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      have hq_lt_b1 : q < b₁ := lt_of_lt_of_le hq_lt hb₂₁
      have hc_mod : c.1 % b₁ = q := by
        dsimp only [c]; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq_lt_b1]
      have hc_div : c.1 / b₁ = 2 ^ t := by
        dsimp only [c]; rw [Nat.mul_add_div hb₁, Nat.div_eq_of_lt hq_lt_b1, add_zero]
      by_cases hrow : row.1 < b₁
      · rw [binaryConstructionParityCheck_apply_lt b₁ b₂ n hrow c, hc_mod]
        have hne_r : row ≠ r := fun h ↦ hr (h ▸ hrow)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_r, add_zero]
        by_cases heq : r₀ = row
        · subst heq; simp [r₀]
        · have hne : row.1 ≠ q := fun h ↦ heq (Fin.ext h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm heq)]
      · rw [binaryConstructionParityCheck_apply_ge b₁ b₂ n (by omega) c, hc_mod, hc_div]
        dsimp only
        have hne_r0 : row ≠ r₀ := fun h ↦ hrow (h ▸ (lt_of_lt_of_le hq_lt hb₂₁))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_r0, zero_add]
        by_cases hq_row : (row.1 - b₁) / s = q % b₂
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_row h, binaryTuple_apply, Nat.testBit_two_pow]
          simp only [decide_eq_true_eq]
          by_cases ht_row : t = (row.1 - b₁) % s
          · have hrow_eq : row = r := by
              apply Fin.ext
              have hd1 := Nat.div_add_mod (row.1 - b₁) s
              have hd2 := Nat.div_add_mod (r.1 - b₁) s
              rw [hq_row, Nat.mod_eq_of_lt hq_lt] at hd1
              change s * q + (row.1 - b₁) % s = row.1 - b₁ at hd1
              change s * q + t = r.1 - b₁ at hd2
              omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_row h,
              ite_eq_left_iff.mpr fun h ↦ absurd hrow_eq h]
          · have hrow_ne : row ≠ r := fun h ↦ ht_row (by
              have hv := congrArg Fin.val h; dsimp only [t] at hv ⊢; rw [hv])
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_row,
              ite_eq_right_iff.mpr fun h ↦ absurd h hrow_ne]
        · have hrow_ne : row ≠ r := fun h ↦ hq_row (by
            have hv := congrArg Fin.val h; dsimp only [q] at hv ⊢; rw [hv, Nat.mod_eq_of_lt hq_lt])
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_row,
            ite_eq_right_iff.mpr fun h ↦ absurd h hrow_ne]
    have hsum_in : Pi.single r₀ (1 : ZMod 2) + Pi.single r (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range (binaryConstructionParityCheck b₁ b₂ n)ᵀ.row) :=
      hcol_c ▸ hcol_mem c
    have hsub_in := Submodule.sub_mem _ hsum_in (hsingle_lt r₀ (lt_of_lt_of_le hq_lt hb₂₁))
    rwa [add_sub_cancel_left] at hsub_in

/-- **Exact rank and dimension of `binaryConstructionCode b 1 n` (`b₂ = 1`, line 425)**: when
`b + 1 ≤ n`, `binaryConstructionCode b 1 n` has dimension `n - (b + ceilLog2 (ceilDiv n b))`. -/
theorem finrank_binaryConstructionCode_one {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n) :
    Module.finrank (ZMod 2) (binaryConstructionCode b 1 n) =
      n - (b + ceilLog2 (ceilDiv n b)) := by
  have hl_gt : 1 < ceilDiv n b := by
    have hlt := lt_ceilDiv_of_lt (show b < n by omega) hb
    rw [Nat.div_self hb] at hlt
    exact hlt
  have hpow_lt : 2 ^ (ceilLog2 (ceilDiv n b) - 1) < (n + b - 1) / b :=
    two_pow_ceilLog2_sub_one_lt hl_gt
  have hmul_le : (2 ^ (ceilLog2 (ceilDiv n b) - 1) + 1) * b ≤ n + b - 1 :=
    (Nat.le_div_iff_mul_le hb).mp (by omega)
  have hfull : b * 2 ^ (ceilLog2 (ceilDiv n b) - 1) + 1 ≤ n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hmul_le
    omega
  rw [binaryConstructionCode_def, Matrix.finrank_checkedBy, Fintype.card_fin,
    rank_binaryConstructionParityCheck le_rfl hb (by omega) (Or.inr hfull), one_mul]

/-- **Rate optimality of `binaryConstructionCode b 1 n` for `(b + 1) < n < 3 * b`**
(Section IV, lines 437–438): every binary `(b, 1)`-code `C` of length `n` (`b + 1 < n < 3 * b`)
satisfies `Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (binaryConstructionCode b 1 n)`. -/
theorem finrank_le_finrank_binaryConstructionCode_of_lt_three_mul {b n : ℕ}
    (hbn : b + 1 < n) (hn : n < 3 * b)
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hrec : IsTwoBurstRecoverable b 1 C) :
    Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (binaryConstructionCode b 1 n) := by
  have hb : 1 < b := by omega
  have hdim_le : Module.finrank (ZMod 2) C ≤ n - (b + 1) :=
    finrank_le_sub_of_isTwoBurstRecoverable hrec hbn.le
  rw [finrank_binaryConstructionCode_one (by omega) hbn.le]
  by_cases hle : n ≤ 2 * b
  · have hl : ceilDiv n b = 2 := ceilDiv_eq_two (by omega) hle
    rw [hl, ceilLog2_two]
    exact hdim_le
  · have hl : ceilDiv n b = 3 := ceilDiv_eq_three (by omega) hn.le
    rw [hl, ceilLog2_three]
    have hne : Module.finrank (ZMod 2) C ≠ n - (b + 1) := fun heq ↦
      not_exists_twoBurst_zmodTwo_of_two_mul_lt hb (by omega) ⟨C, heq, hrec⟩
    omega

/-- Concrete rank-drop witness for `b₂ > 1` in `H_bin` (line 425): at `b₁ = 4, b₂ = 2, n = 9`,
`binaryConstructionCode 4 2 9` has dimension `2 > 1 = 9 - (4 + 2 * ceilLog2 (ceilDiv 9 4))`
because row `7` of `binaryConstructionParityCheck 4 2 9` is identically zero. -/
theorem binaryConstructionCode_rank_drop_example :
    9 - (4 + 2 * ceilLog2 (ceilDiv 9 4)) <
      Module.finrank (ZMod 2) (binaryConstructionCode 4 2 9) := by
  have hdim_ge : 2 ≤ Module.finrank (ZMod 2) (binaryConstructionCode 4 2 9) := by
    let v₁ : Fin 9 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1, 0, 0]
    let v₂ : Fin 9 → ZMod 2 := ![0, 1, 0, 1, 0, 1, 0, 1, 0]
    have hrow_lt : ∀ (r : Fin (4 + 2 * ceilLog2 (ceilDiv 9 4))) (hr : r.1 < 4) (c : Fin 9),
        binaryConstructionParityCheck 4 2 9 r c = if r.1 = c.1 % 4 then 1 else 0 :=
      fun r hr c ↦ binaryConstructionParityCheck_apply_lt 4 2 9 hr c
    have hrow_ge : ∀ (r : Fin (4 + 2 * ceilLog2 (ceilDiv 9 4))) (hr : 4 ≤ r.1) (c : Fin 9),
        binaryConstructionParityCheck 4 2 9 r c =
          if (r.1 - 4) / 2 = (c.1 % 4) % 2 then
            if (c.1 / 4).testBit ((r.1 - 4) % 2) then 1 else 0
          else 0 := fun r hr c ↦ by
      rw [binaryConstructionParityCheck_apply_ge 4 2 9 hr c]; rfl
    have hv1_mem : v₁ ∈ binaryConstructionCode 4 2 9 := by
      rw [binaryConstructionCode_def, Matrix.mem_checkedBy_iff]
      ext ⟨rv, hrv⟩
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_eight]
      have hrv8 : rv < 8 := by
        have h8 : 4 + 2 * ceilLog2 (ceilDiv 9 4) = 8 := by decide
        omega
      by_cases hlt4 : rv < 4
      · simp only [hrow_lt ⟨rv, hrv⟩ hlt4, Pi.zero_apply]
        interval_cases rv <;> decide +revert
      · have hge4 : 4 ≤ rv := by omega
        simp only [hrow_ge ⟨rv, hrv⟩ hge4, Pi.zero_apply]
        interval_cases rv <;> decide +revert
    have hv2_mem : v₂ ∈ binaryConstructionCode 4 2 9 := by
      rw [binaryConstructionCode_def, Matrix.mem_checkedBy_iff]
      ext ⟨rv, hrv⟩
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_eight]
      have hrv8 : rv < 8 := by
        have h8 : 4 + 2 * ceilLog2 (ceilDiv 9 4) = 8 := by decide
        omega
      by_cases hlt4 : rv < 4
      · simp only [hrow_lt ⟨rv, hrv⟩ hlt4, Pi.zero_apply]
        interval_cases rv <;> decide +revert
      · have hge4 : 4 ≤ rv := by omega
        simp only [hrow_ge ⟨rv, hrv⟩ hge4, Pi.zero_apply]
        interval_cases rv <;> decide +revert
    have hli : LinearIndependent (ZMod 2) ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂, mul_one, mul_zero, add_zero,
        zero_add] at h0 h1
      intro i; fin_cases i
      · exact h0
      · exact h1
    let S := Submodule.span (ZMod 2) (Set.range ![v₁, v₂])
    have hS_le : S ≤ binaryConstructionCode 4 2 9 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hv1_mem
      · exact hv2_mem
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank (ZMod 2) S := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank (ZMod 2) (binaryConstructionCode 4 2 9) := Submodule.finrank_mono hS_le
  have hformula : 9 - (4 + 2 * ceilLog2 (ceilDiv 9 4)) = 1 := by decide
  omega

end BinaryConstruction

end Papers.arxiv_2405_06621

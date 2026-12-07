module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo
   Bai, Gong Zhang, Hanxu Hou, "Generalized Simple Regenerating Codes: Trading Sub-packetization
   and Fault Tolerance", arXiv:2309.01963 (v1), https://arxiv.org/abs/2309.01963v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_01963.Construction

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases

/-!
# Generalized Simple Regenerating Codes: Multi-Symbol Erasure Repair (`a = 1`)

This module formalizes Section 2.3 and Appendix 1 of Jiang,
Shi, Huang, Bai, Zhang, and Hou (`arXiv:2309.01963v1`), establishing multi-symbol erasure repair
for `(n, k, m, a = 1)` Generalized Simple Regenerating Codes (GSRCs) over any field `F`.

## Main declarations

* `Papers.arxiv_2309_01963.codedGroup`, `Papers.arxiv_2309_01963.codedGroupOf`,
  `Papers.arxiv_2309_01963.codedGroupElem`: the `(m + 1)`-element coded groups `P_{j, 0}` of
  Eq. (3), their partition of `Fin n × Fin (m + 1)`, and single-symbol recovery
  within a coded group (`codedGroup_eq_zero_of_unique_erasure`).
* `Papers.arxiv_2309_01963.theorem1`: Theorem 1, proving that every symbol
  erasure pattern of size at most `2 * r + 1` (`r = n - k`) in an `(n, k, m, a = 1)`-GSRC is
  correctable.
* `Papers.arxiv_2309_01963.IsCaseIErasure`, `Papers.arxiv_2309_01963.theorem2_not_caseI`,
  `Papers.arxiv_2309_01963.caseI_parityCol_not_correctable`: characterization of Case I
  `(2r + 2)`-symbol erasures, Theorem 2, and unrecoverability when one erased
  column is the parity column `m`.
* `Papers.arxiv_2309_01963.caseIA`, `Papers.arxiv_2309_01963.caseIB`,
  `Papers.arxiv_2309_01963.caseIQ`, `Papers.arxiv_2309_01963.caseIQj`,
  `Papers.arxiv_2309_01963.isCorrectableErasure_caseI_iff_exists_det_ne_zero`,
  `Papers.arxiv_2309_01963.det_caseI_vandermonde_eq`: Appendix 1 determinant criterion for
  Case I erasures in two data columns `t₁ < t₂ < m` and the exact cofactor expansion.
* `Papers.arxiv_2309_01963.corollary3_recovery_prob_rat`,
  `Papers.arxiv_2309_01963.corollary3_recovery_prob`: Corollary 3, proving
  that the fraction of correctable `(2r + 2)`-symbol erasure patterns is at least
  `1 - C(m + 1, 2) * C(n, r + 1) / C((m + 1) * n, 2 * r + 2)`.

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 2.3,
  Eq. (3), Theorem 1, Theorem 2, Corollary 3
  (`\label{col3}`, Eq. (4)), and Appendix 1 (`\label{app.1}`, Eq. (7)).

## Formalization Notes

See `README.md#formalization-notes` regarding Appendix 1, where the
cofactor sum omits the alternating signs `(-1)^(r + u)` (0-based, `u = 0, …, r`).
-/

public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Coded groups for `a = 1` (Eq. (3)) -/

section CodedGroups

private lemma natAdd_zero_ne_castAdd_one {m : ℕ} (t : Fin m) :
    Fin.natAdd m (0 : Fin 1) ≠ Fin.castAdd 1 t := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_zero, add_zero, Fin.val_castAdd] at hv
  omega

/-- Coded group `P_{j, 0}` from Eq. (3) of Section 2.3 for `a = 1`, consisting
of the parity symbol `(j, m)` and the `m` data symbols `(⟨j - t - 1⟩, t)` for `t : Fin m`. -/
@[expose] def codedGroup (n m : ℕ) [NeZero n] (j : Fin n) : Finset (Fin n × Fin (m + 1)) :=
  insert (j, Fin.natAdd m 0)
    (Finset.univ.image fun t : Fin m ↦ (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t))

/-- Defining formula for `codedGroup`. -/
theorem codedGroup_def (n m : ℕ) [NeZero n] (j : Fin n) :
    codedGroup n m j =
      insert (j, Fin.natAdd m 0)
        (Finset.univ.image fun t : Fin m ↦ (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t)) :=
  rfl

/-- Membership characterization for `codedGroup`. -/
@[simp, grind =]
theorem mem_codedGroup_iff {n m : ℕ} [NeZero n] {j : Fin n} {p : Fin n × Fin (m + 1)} :
    p ∈ codedGroup n m j ↔
      p = (j, Fin.natAdd m 0) ∨
        ∃ t : Fin m, (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t) = p := by
  simp [codedGroup_def]

theorem parity_mem_codedGroup (n m : ℕ) [NeZero n] (j : Fin n) :
    (j, Fin.natAdd m 0) ∈ codedGroup n m j :=
  mem_codedGroup_iff.mpr (Or.inl rfl)

theorem data_mem_codedGroup (n m : ℕ) [NeZero n] (j : Fin n) (t : Fin m) :
    (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t) ∈ codedGroup n m j :=
  mem_codedGroup_iff.mpr (Or.inr ⟨t, rfl⟩)

/-- Every coded group `P_{j, 0}` has cardinality `m + 1`. -/
theorem codedGroup_card (n m : ℕ) [NeZero n] (j : Fin n) :
    (codedGroup n m j).card = m + 1 := by
  rw [codedGroup_def, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    exact Fin.castAdd_injective m 1 (congrArg Prod.snd h)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t ht
    exact natAdd_zero_ne_castAdd_one t (congrArg Prod.snd ht).symm

/-- Unique coded-group index `j` containing a coordinate `p : Fin n × Fin (m + 1)`. -/
@[expose] def codedGroupOf (n m : ℕ) [NeZero n] (p : Fin n × Fin (m + 1)) : Fin n :=
  Fin.addCases (fun t : Fin m ↦ gsrcShiftFwd p.1 ((t : ℕ) + 1)) (fun _ : Fin 1 ↦ p.1) p.2

/-- Defining formula for `codedGroupOf`. -/
theorem codedGroupOf_def (n m : ℕ) [NeZero n] (p : Fin n × Fin (m + 1)) :
    codedGroupOf n m p =
      Fin.addCases (fun t : Fin m ↦ gsrcShiftFwd p.1 ((t : ℕ) + 1)) (fun _ : Fin 1 ↦ p.1) p.2 :=
  rfl

@[simp, grind =]
theorem codedGroupOf_castAdd (n m : ℕ) [NeZero n] (i : Fin n) (t : Fin m) :
    codedGroupOf n m (i, Fin.castAdd 1 t) = gsrcShiftFwd i ((t : ℕ) + 1) := by
  rw [codedGroupOf_def, Fin.addCases_left]

@[simp, grind =]
theorem codedGroupOf_natAdd (n m : ℕ) [NeZero n] (j : Fin n) :
    codedGroupOf n m (j, Fin.natAdd m 0) = j := by
  rw [codedGroupOf_def, Fin.addCases_right]

theorem mem_codedGroup_codedGroupOf {n m : ℕ} [NeZero n] (p : Fin n × Fin (m + 1)) :
    p ∈ codedGroup n m (codedGroupOf n m p) := by
  rcases p with ⟨i, col⟩
  refine Fin.addCases (fun t ↦ ?_) (fun u ↦ ?_) col
  · rw [codedGroupOf_castAdd]
    have h := data_mem_codedGroup n m (gsrcShiftFwd i ((t : ℕ) + 1)) t
    rwa [gsrcShiftBack_gsrcShiftFwd] at h
  · fin_cases u
    simp

theorem codedGroupOf_eq_of_mem {n m : ℕ} [NeZero n] {p : Fin n × Fin (m + 1)} {j : Fin n}
    (hp : p ∈ codedGroup n m j) : codedGroupOf n m p = j := by
  rcases mem_codedGroup_iff.mp hp with rfl | ⟨t, rfl⟩
  · exact codedGroupOf_natAdd n m j
  · rw [codedGroupOf_castAdd, gsrcShiftFwd_gsrcShiftBack]

@[grind =]
theorem mem_codedGroup_iff_codedGroupOf_eq {n m : ℕ} [NeZero n]
    {p : Fin n × Fin (m + 1)} {j : Fin n} :
    p ∈ codedGroup n m j ↔ codedGroupOf n m p = j :=
  ⟨codedGroupOf_eq_of_mem, fun h ↦ h ▸ mem_codedGroup_codedGroupOf p⟩

/-- Every coordinate `p : Fin n × Fin (m + 1)` belongs to a unique coded group
`codedGroup n m j`. -/
theorem existsUnique_mem_codedGroup {n m : ℕ} [NeZero n]
    (p : Fin n × Fin (m + 1)) :
    ∃! j : Fin n, p ∈ codedGroup n m j :=
  ⟨codedGroupOf n m p, mem_codedGroup_codedGroupOf p,
    fun _ hj ↦ (codedGroupOf_eq_of_mem hj).symm⟩

/-- Distinct coded groups `codedGroup n m j₁` and `codedGroup n m j₂` are pairwise disjoint. -/
theorem pairwiseDisjoint_codedGroup (n m : ℕ) [NeZero n] :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (codedGroup n m) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (codedGroup n m j₁) (codedGroup n m j₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((codedGroupOf_eq_of_mem hp₁).symm.trans (codedGroupOf_eq_of_mem hp₂))

/-- The unique coordinate of `codedGroup n m j` lying in column `col : Fin (m + 1)`. -/
@[expose] def codedGroupElem (n m : ℕ) [NeZero n] (j : Fin n) (col : Fin (m + 1)) :
    Fin n × Fin (m + 1) :=
  Fin.addCases (fun t : Fin m ↦ (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t))
    (fun _ : Fin 1 ↦ (j, Fin.natAdd m 0)) col

/-- Defining formula for `codedGroupElem`. -/
theorem codedGroupElem_def (n m : ℕ) [NeZero n] (j : Fin n) (col : Fin (m + 1)) :
    codedGroupElem n m j col =
      Fin.addCases (fun t : Fin m ↦ (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t))
        (fun _ : Fin 1 ↦ (j, Fin.natAdd m 0)) col :=
  rfl

@[simp, grind =]
theorem codedGroupElem_castAdd (n m : ℕ) [NeZero n] (j : Fin n) (t : Fin m) :
    codedGroupElem n m j (Fin.castAdd 1 t) =
      (gsrcShiftBack j ((t : ℕ) + 1), Fin.castAdd 1 t) := by
  rw [codedGroupElem_def, Fin.addCases_left]

@[simp, grind =]
theorem codedGroupElem_natAdd (n m : ℕ) [NeZero n] (j : Fin n) :
    codedGroupElem n m j (Fin.natAdd m 0) = (j, Fin.natAdd m 0) := by
  rw [codedGroupElem_def, Fin.addCases_right]

@[simp]
theorem codedGroupElem_snd (n m : ℕ) [NeZero n] (j : Fin n) (col : Fin (m + 1)) :
    (codedGroupElem n m j col).2 = col := by
  refine Fin.addCases (fun _ ↦ ?_) (fun u ↦ ?_) col
  · simp
  · fin_cases u; simp

theorem codedGroupElem_mem_codedGroup (n m : ℕ) [NeZero n] (j : Fin n) (col : Fin (m + 1)) :
    codedGroupElem n m j col ∈ codedGroup n m j := by
  refine Fin.addCases (fun _ ↦ ?_) (fun u ↦ ?_) col
  · simp
  · fin_cases u; simp

@[simp]
theorem codedGroupOf_codedGroupElem (n m : ℕ) [NeZero n] (j : Fin n) (col : Fin (m + 1)) :
    codedGroupOf n m (codedGroupElem n m j col) = j :=
  codedGroupOf_eq_of_mem (codedGroupElem_mem_codedGroup n m j col)

theorem codedGroupElem_eq_of_mem {n m : ℕ} [NeZero n] {j : Fin n} {p : Fin n × Fin (m + 1)}
    (hp : p ∈ codedGroup n m j) : codedGroupElem n m j p.2 = p := by
  rcases mem_codedGroup_iff.mp hp with rfl | ⟨t, rfl⟩
  · exact codedGroupElem_natAdd n m j
  · exact codedGroupElem_castAdd n m j t

theorem codedGroupElem_injective (n m : ℕ) [NeZero n] (col : Fin (m + 1)) :
    Function.Injective (fun j : Fin n ↦ codedGroupElem n m j col) := by
  intro j₁ j₂ h
  have h1 := congrArg (codedGroupOf n m) h
  simpa only [codedGroupOf_codedGroupElem] using h1

/-- Single-symbol recovery within a coded group (Section 2.3, L270): if `c ∈ gsrcArrayCode C_col α`
(`a = 1`) vanishes on every symbol of `codedGroup n m j` except possibly `e ∈ codedGroup n m j`,
then `c e.1 e.2 = 0`. -/
theorem codedGroup_eq_zero_of_unique_erasure {F : Type*} [Field F] {n m : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {c : Fin n → (Fin (m + 1) → F)}
    (hc : c ∈ gsrcArrayCode (m := m) (a := 1) C_col α) {j : Fin n} {e : Fin n × Fin (m + 1)}
    (he : e ∈ codedGroup n m j) (hother : ∀ p ∈ codedGroup n m j, p ≠ e → c p.1 p.2 = 0) :
    c e.1 e.2 = 0 := by
  have hpar := mem_gsrcArrayCode_parity hc j (0 : Fin 1)
  simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, add_zero] at hpar
  rcases mem_codedGroup_iff.mp he with rfl | ⟨t₀, rfl⟩
  · rw [hpar]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    refine hother _ (data_mem_codedGroup n m j t) fun h ↦ ?_
    exact natAdd_zero_ne_castAdd_one t (congrArg Prod.snd h).symm
  · have hpar0 : c j (Fin.natAdd m 0) = 0 := by
      refine hother _ (parity_mem_codedGroup n m j) fun h ↦ ?_
      exact natAdd_zero_ne_castAdd_one t₀ (congrArg Prod.snd h)
    rw [hpar0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀)] at hpar
    have hrest : ∑ t ∈ Finset.univ.erase t₀,
        c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd 1 t) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne_t : t ≠ t₀ := (Finset.mem_erase.mp ht).1
      refine hother _ (data_mem_codedGroup n m j t) fun h ↦ ?_
      exact hne_t (Fin.castAdd_injective m 1 (congrArg Prod.snd h))
    rw [hrest, add_zero] at hpar
    exact hpar.symm

end CodedGroups

/-! ### Theorem 1: Multi-symbol fault tolerance `2r + 1` for `a = 1` -/

section Theorem1

private def colErasures {n m : ℕ} (E : Finset (Fin n × Fin (m + 1))) (col : Fin (m + 1)) :
    Finset (Fin n) :=
  (E.filter fun p ↦ p.2 = col).image Prod.fst

private lemma mem_colErasures_iff {n m : ℕ} {E : Finset (Fin n × Fin (m + 1))}
    {col : Fin (m + 1)} {i : Fin n} :
    i ∈ colErasures E col ↔ (i, col) ∈ E := by
  simp only [colErasures, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨i, col, ⟨h, rfl⟩, rfl⟩

private lemma card_colErasures {n m : ℕ} (E : Finset (Fin n × Fin (m + 1))) (col : Fin (m + 1)) :
    (colErasures E col).card = (E.filter fun p ↦ p.2 = col).card := by
  rw [colErasures, Finset.card_image_of_injOn]
  intro p hp q hq hpq
  have hp2 : p.2 = col := (Finset.mem_filter.mp hp).2
  have hq2 : q.2 = col := (Finset.mem_filter.mp hq).2
  exact Prod.ext hpq (hp2.trans hq2.symm)

private lemma dataCol_eq_zero_of_card_le {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ}
    [NeZero n] {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) {α : F} {c : Fin n → (Fin (m + 1) → F)}
    (hc : c ∈ gsrcArrayCode (m := m) (a := 1) C_col α) {E : Finset (Fin n × Fin (m + 1))}
    (hc0 : ∀ p ∉ E, c p.1 p.2 = 0) {t : Fin m}
    (ht : (colErasures E (Fin.castAdd 1 t)).card ≤ n - k) (j : Fin n) :
    c j (Fin.castAdd 1 t) = 0 := by
  let v : Fin n → F := fun i ↦ c i (Fin.castAdd 1 t)
  have hvC : v ∈ C_col := mem_gsrcArrayCode_col hc t
  have hsupp : Function.support v ⊆ (colErasures E (Fin.castAdd 1 t) : Set (Fin n)) := by
    intro i hi
    rw [Finset.mem_coe, mem_colErasures_iff]
    by_contra hiE
    exact hi (hc0 (i, Fin.castAdd 1 t) hiE)
  have hncard : (Function.support v).ncard ≤ Fintype.card (Fin n) - Module.finrank F C_col := by
    calc (Function.support v).ncard
      _ ≤ ((colErasures E (Fin.castAdd 1 t) : Set (Fin n))).ncard := Set.ncard_le_ncard hsupp
      _ = (colErasures E (Fin.castAdd 1 t)).card := Set.ncard_coe_finset _
      _ ≤ n - k := ht
      _ = Fintype.card (Fin n) - Module.finrank F C_col := by rw [Fintype.card_fin, hfin]
  by_contra hvj
  have hv0 : v ≠ 0 := fun h ↦ hvj (congrFun h j)
  have hgt := (isMDS_iff_forall_ncard_support_gt hmds.ne_bot).mp hmds v hvC hv0
  omega

private lemma array_eq_zero_of_dataCol_eq_zero {F : Type*} [Field F] {n m : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} {α : F} {c : Fin n → (Fin (m + 1) → F)}
    (hc : c ∈ gsrcArrayCode (m := m) (a := 1) C_col α)
    (hdata : ∀ (j : Fin n) (t : Fin m), c j (Fin.castAdd 1 t) = 0) :
    c = 0 := by
  ext j col
  refine Fin.addCases (fun t ↦ hdata j t) (fun u ↦ ?_) col
  fin_cases u
  simp only [Pi.zero_apply]
  rw [mem_gsrcArrayCode_parity hc j ⟨0, _⟩]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hdata, mul_zero]

private lemma exists_unique_erasure_in_col {n m s : ℕ} [NeZero n]
    {E : Finset (Fin n × Fin (m + 1))} (hE : E.card ≤ 2 * s + 1) {ℓ : Fin m}
    (hℓ : s + 1 ≤ (colErasures E (Fin.castAdd 1 ℓ)).card) :
    ∃ i₀ ∈ colErasures E (Fin.castAdd 1 ℓ),
      ∀ p ∈ codedGroup n m (codedGroupOf n m (i₀, Fin.castAdd 1 ℓ)),
        p ≠ (i₀, Fin.castAdd 1 ℓ) → p ∉ E := by
  let S := colErasures E (Fin.castAdd 1 ℓ)
  let G : Fin n → Finset (Fin n × Fin (m + 1)) :=
    fun i ↦ E ∩ codedGroup n m (codedGroupOf n m (i, Fin.castAdd 1 ℓ))
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint G := by
    intro i₁ _ i₂ _ hne
    change Disjoint (G i₁) (G i₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hg₁ : codedGroupOf n m p = codedGroupOf n m (i₁, Fin.castAdd 1 ℓ) :=
      codedGroupOf_eq_of_mem (Finset.mem_inter.mp hp₁).2
    have hg₂ : codedGroupOf n m p = codedGroupOf n m (i₂, Fin.castAdd 1 ℓ) :=
      codedGroupOf_eq_of_mem (Finset.mem_inter.mp hp₂).2
    have hshift : gsrcShiftFwd i₁ ((ℓ : ℕ) + 1) = gsrcShiftFwd i₂ ((ℓ : ℕ) + 1) := by
      simpa only [codedGroupOf_castAdd] using hg₁.symm.trans hg₂
    exact hne (gsrcShiftFwd_injective ((ℓ : ℕ) + 1) hshift)
  have hsum_le : ∑ i ∈ S, (G i).card ≤ E.card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp ↦ ?_
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    exact (Finset.mem_inter.mp hpi).1
  by_contra hnone
  push Not at hnone
  have htwo : ∀ i ∈ S, 2 ≤ (G i).card := by
    intro i hi
    obtain ⟨p, hp_cg, hp_ne, hp_E⟩ := hnone i hi
    have he_mem : (i, Fin.castAdd 1 ℓ) ∈ G i :=
      Finset.mem_inter.mpr ⟨mem_colErasures_iff.mp hi, mem_codedGroup_codedGroupOf _⟩
    have hp_mem : p ∈ G i := Finset.mem_inter.mpr ⟨hp_E, hp_cg⟩
    have hsub : ({(i, Fin.castAdd 1 ℓ), p} : Finset (Fin n × Fin (m + 1))) ⊆ G i := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact he_mem
      · rw [Finset.mem_singleton.mp hq']
        exact hp_mem
    have hpair : ({(i, Fin.castAdd 1 ℓ), p} : Finset (Fin n × Fin (m + 1))).card = 2 :=
      Finset.card_pair hp_ne.symm
    exact hpair ▸ Finset.card_le_card hsub
  have hge : 2 * S.card ≤ ∑ i ∈ S, (G i).card := by
    calc 2 * S.card = ∑ _i ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S, (G i).card := Finset.sum_le_sum htwo
  change s + 1 ≤ S.card at hℓ
  omega

/-- Finset version of Theorem 1: any symbol erasure pattern `E` of cardinality at
most `2 * (n - k) + 1` in an `(n, k, m, a = 1)`-GSRC is correctable. -/
theorem theorem1_finset {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) (E : Finset (Fin n × Fin (m + 1))) (hE : E.card ≤ 2 * (n - k) + 1) :
    LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
      (E : Set (Fin n × Fin (m + 1))) := by
  rw [LinearCode.isCorrectableErasure_iff]
  intro w hw hw0
  have hc : (fun j col ↦ w (j, col)) ∈ gsrcArrayCode (m := m) (a := 1) C_col α :=
    mem_gsrcLinearCode_iff.mp hw
  suffices hzero : ∀ (N : ℕ) (E' : Finset (Fin n × Fin (m + 1))),
      E'.card = N → E'.card ≤ 2 * (n - k) + 1 →
      (∀ p ∉ E', w p = 0) → (fun j col ↦ w (j, col)) = 0 by
    have h0 := hzero E.card E rfl hE hw0
    ext ⟨j, col⟩
    exact congrFun (congrFun h0 j) col
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro E' hN hE' hwE'
    by_cases hcase1 : ∀ t : Fin m, (colErasures E' (Fin.castAdd 1 t)).card ≤ n - k
    · have hdata : ∀ (j : Fin n) (t : Fin m), w (j, Fin.castAdd 1 t) = 0 :=
        fun j t ↦ dataCol_eq_zero_of_card_le hmds hfin hc hwE' (hcase1 t) j
      exact array_eq_zero_of_dataCol_eq_zero hc hdata
    · push Not at hcase1
      obtain ⟨ℓ, hℓ⟩ := hcase1
      obtain ⟨i₀, hi₀, huniq⟩ := exists_unique_erasure_in_col hE' hℓ
      have he_mem : (i₀, Fin.castAdd 1 ℓ) ∈ E' := mem_colErasures_iff.mp hi₀
      have hwi₀ : w (i₀, Fin.castAdd 1 ℓ) = 0 :=
        codedGroup_eq_zero_of_unique_erasure hc (mem_codedGroup_codedGroupOf _)
          fun p hp hne ↦ hwE' p (huniq p hp hne)
      let E'' := E'.erase (i₀, Fin.castAdd 1 ℓ)
      have hcard'' : E''.card < N := by
        rw [← hN]
        exact Finset.card_erase_lt_of_mem he_mem
      have hwE'' : ∀ p ∉ E'', w p = 0 := by
        intro p hp
        by_cases hpe : p = (i₀, Fin.castAdd 1 ℓ)
        · exact hpe ▸ hwi₀
        · exact hwE' p fun hp' ↦ hp (Finset.mem_erase.mpr ⟨hpe, hp'⟩)
      exact ih E''.card hcard'' E'' rfl (hcard''.le.trans (hN ▸ hE')) hwE''

/-- **Theorem 1**: In an `(n, k, m, a = 1)`-GSRC over any field `F` with `(n, k)`
MDS column code `C_col` (`1 ≤ m`, `1 ≤ k`, `k < n`, `m + 1 ≤ n`), every symbol erasure pattern `E`
of size `E.ncard ≤ 2 * (n - k) + 1` is correctable. -/
theorem theorem1 {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (_hm : 1 ≤ m) (_hk : 1 ≤ k) (_hkn : k < n) (_hmn : m + 1 ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) (E : Set (Fin n × Fin (m + 1))) (hE : E.ncard ≤ 2 * (n - k) + 1) :
    LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α) E := by
  classical
  have hfinset : E.toFinset.card ≤ 2 * (n - k) + 1 := by
    rwa [← Set.ncard_eq_toFinset_card']
  have hcorr := theorem1_finset hmds hfin α E.toFinset hfinset
  rwa [Set.coe_toFinset] at hcorr

end Theorem1

/-! ### Case I definition, Theorem 2, and parity-column unrecoverability -/

section Theorem2AndCaseI

/-- A symbol erasure pattern `E : Finset (Fin n × Fin (m + 1))` is a **Case I erasure pattern**
(Section 2.3 Theorem 2 / Appendix 1) if `E` consists of `2 * r + 2` symbols lying in two
distinct columns `c₁ ≠ c₂` (`r + 1` symbols in each column) and inside `r + 1` coded groups
`{codedGroup n m j | j ∈ G}` (`G.card = r + 1`). -/
def IsCaseIErasure (n m r : ℕ) [NeZero n] (E : Finset (Fin n × Fin (m + 1))) : Prop :=
  E.card = 2 * r + 2 ∧
    ∃ (c₁ c₂ : Fin (m + 1)) (G : Finset (Fin n)),
      c₁ ≠ c₂ ∧ G.card = r + 1 ∧
      (∀ p ∈ E, (p.2 = c₁ ∨ p.2 = c₂) ∧ codedGroupOf n m p ∈ G) ∧
      (E.filter fun p ↦ p.2 = c₁).card = r + 1 ∧
      (E.filter fun p ↦ p.2 = c₂).card = r + 1

/-- Defining formula for `IsCaseIErasure`. -/
theorem isCaseIErasure_def (n m r : ℕ) [NeZero n] (E : Finset (Fin n × Fin (m + 1))) :
    IsCaseIErasure n m r E ↔
      E.card = 2 * r + 2 ∧
        ∃ (c₁ c₂ : Fin (m + 1)) (G : Finset (Fin n)),
          c₁ ≠ c₂ ∧ G.card = r + 1 ∧
          (∀ p ∈ E, (p.2 = c₁ ∨ p.2 = c₂) ∧ codedGroupOf n m p ∈ G) ∧
          (E.filter fun p ↦ p.2 = c₁).card = r + 1 ∧
          (E.filter fun p ↦ p.2 = c₂).card = r + 1 :=
  Iff.rfl

private lemma disjoint_image_codedGroupElem {n m : ℕ} [NeZero n] {c₁ c₂ : Fin (m + 1)}
    (hc12 : c₁ ≠ c₂) (G : Finset (Fin n)) :
    Disjoint (G.image fun j ↦ codedGroupElem n m j c₁)
      (G.image fun j ↦ codedGroupElem n m j c₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, h2⟩
  have hcol : c₂ = c₁ := by simpa only [codedGroupElem_snd] using congrArg Prod.snd h2
  exact hc12 hcol.symm

private lemma filter_union_image_codedGroupElem {n m : ℕ} [NeZero n] {c₁ c₂ : Fin (m + 1)}
    (hc12 : c₁ ≠ c₂) (G : Finset (Fin n)) :
    ((G.image (fun j ↦ codedGroupElem n m j c₁) ∪
      G.image (fun j ↦ codedGroupElem n m j c₂)).filter fun p ↦ p.2 = c₁) =
      G.image (fun j ↦ codedGroupElem n m j c₁) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hcol⟩
    · exact ⟨j, hj, rfl⟩
    · simp only [codedGroupElem_snd] at hcol
      exact absurd hcol.symm hc12
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Or.inl ⟨j, hj, rfl⟩, codedGroupElem_snd n m j c₁⟩

/-- Explicit union-of-images characterization of `IsCaseIErasure`. -/
theorem isCaseIErasure_iff_exists_image_union {n m r : ℕ} [NeZero n]
    {E : Finset (Fin n × Fin (m + 1))} :
    IsCaseIErasure n m r E ↔
      ∃ (c₁ c₂ : Fin (m + 1)) (G : Finset (Fin n)),
        c₁ ≠ c₂ ∧ G.card = r + 1 ∧
        E = G.image (fun j ↦ codedGroupElem n m j c₁) ∪
          G.image (fun j ↦ codedGroupElem n m j c₂) := by
  constructor
  · rintro ⟨hcard, c₁, c₂, G, hc12, hG, hall, _, _⟩
    refine ⟨c₁, c₂, G, hc12, hG, ?_⟩
    have hsub : E ⊆ G.image (fun j ↦ codedGroupElem n m j c₁) ∪
        G.image (fun j ↦ codedGroupElem n m j c₂) := by
      intro p hp
      rcases hall p hp with ⟨hcol, hjG⟩
      have hpeq : codedGroupElem n m (codedGroupOf n m p) p.2 = p :=
        codedGroupElem_eq_of_mem (mem_codedGroup_codedGroupOf p)
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hcol with h1 | h2
      · exact Or.inl ⟨codedGroupOf n m p, hjG, h1 ▸ hpeq⟩
      · exact Or.inr ⟨codedGroupOf n m p, hjG, h2 ▸ hpeq⟩
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_union_of_disjoint (disjoint_image_codedGroupElem hc12 G),
      Finset.card_image_of_injective _ (codedGroupElem_injective n m c₁),
      Finset.card_image_of_injective _ (codedGroupElem_injective n m c₂), hG, hcard]
    omega
  · rintro ⟨c₁, c₂, G, hc12, hG, rfl⟩
    have hcard : (G.image (fun j ↦ codedGroupElem n m j c₁) ∪
        G.image (fun j ↦ codedGroupElem n m j c₂)).card = 2 * r + 2 := by
      rw [Finset.card_union_of_disjoint (disjoint_image_codedGroupElem hc12 G),
        Finset.card_image_of_injective _ (codedGroupElem_injective n m c₁),
        Finset.card_image_of_injective _ (codedGroupElem_injective n m c₂), hG]
      omega
    have hf2 : ((G.image (fun j ↦ codedGroupElem n m j c₁) ∪
        G.image (fun j ↦ codedGroupElem n m j c₂)).filter fun p ↦ p.2 = c₂) =
        G.image (fun j ↦ codedGroupElem n m j c₂) := by
      rw [Finset.union_comm]
      exact filter_union_image_codedGroupElem hc12.symm G
    refine ⟨hcard, c₁, c₂, G, hc12, hG, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨j, hj, rfl⟩
        exact ⟨Or.inl (codedGroupElem_snd _ _ _ _), by simpa using hj⟩
      · rcases Finset.mem_image.mp hp2 with ⟨j, hj, rfl⟩
        exact ⟨Or.inr (codedGroupElem_snd _ _ _ _), by simpa using hj⟩
    · rw [filter_union_image_codedGroupElem hc12 G,
        Finset.card_image_of_injective _ (codedGroupElem_injective n m c₁), hG]
    · rw [hf2, Finset.card_image_of_injective _ (codedGroupElem_injective n m c₂), hG]

private lemma exists_unique_erasure_of_not_caseI_twoCols {n m r : ℕ} [NeZero n]
    {E : Finset (Fin n × Fin (m + 1))} (hE : E.card = 2 * r + 2)
    (hnot : ¬ IsCaseIErasure n m r E) {c₁ c₂ : Fin (m + 1)} (hc12 : c₁ ≠ c₂)
    (hc₁ : (E.filter fun p ↦ p.2 = c₁).card = r + 1)
    (hc₂ : (E.filter fun p ↦ p.2 = c₂).card = r + 1) :
    ∃ p₀ ∈ E, ∀ q ∈ codedGroup n m (codedGroupOf n m p₀), q ≠ p₀ → q ∉ E := by
  have hall_col : ∀ p ∈ E, p.2 = c₁ ∨ p.2 = c₂ := by
    have hdisj : Disjoint (E.filter fun p ↦ p.2 = c₁) (E.filter fun p ↦ p.2 = c₂) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hc12 ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have hunion_sub : (E.filter fun p ↦ p.2 = c₁) ∪ (E.filter fun p ↦ p.2 = c₂) ⊆ E :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hunion_card :
        ((E.filter fun p ↦ p.2 = c₁) ∪ (E.filter fun p ↦ p.2 = c₂)).card = E.card := by
      rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂, hE]
      omega
    have heq := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
    intro p hp
    rw [← heq, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
    exact hp.imp And.right And.right
  let G : Finset (Fin n) := (E.filter fun p ↦ p.2 = c₁).image (codedGroupOf n m)
  have hG_inj : Set.InjOn (codedGroupOf n m) (E.filter fun p ↦ p.2 = c₁ : Set _) := by
    intro p hp q hq hpq
    have hp1 : p.2 = c₁ := (Finset.mem_filter.mp hp).2
    have hq1 : q.2 = c₁ := (Finset.mem_filter.mp hq).2
    have hpe := codedGroupElem_eq_of_mem (mem_codedGroup_codedGroupOf p)
    have hqe := codedGroupElem_eq_of_mem (mem_codedGroup_codedGroupOf q)
    rw [← hpe, ← hqe, hpq, hp1, hq1]
  have hG_card : G.card = r + 1 := by
    rw [Finset.card_image_of_injOn hG_inj, hc₁]
  have hex_out : ∃ p₀ ∈ E, codedGroupOf n m p₀ ∉ G := by
    by_contra hall_G
    push Not at hall_G
    exact hnot ⟨hE, c₁, c₂, G, hc12, hG_card, fun p hp ↦ ⟨hall_col p hp, hall_G p hp⟩, hc₁, hc₂⟩
  obtain ⟨p₀, hp₀E, hp₀G⟩ := hex_out
  have hp₀_col : p₀.2 = c₂ := by
    rcases hall_col p₀ hp₀E with h1 | h2
    · exact absurd (Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀E, h1⟩, rfl⟩) hp₀G
    · exact h2
  refine ⟨p₀, hp₀E, fun q hqCG hqne hqE ↦ ?_⟩
  have hq_grp : codedGroupOf n m q = codedGroupOf n m p₀ := codedGroupOf_eq_of_mem hqCG
  rcases hall_col q hqE with hq1 | hq2
  · exact hp₀G (hq_grp ▸ Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqE, hq1⟩, rfl⟩)
  · have hpe := codedGroupElem_eq_of_mem (mem_codedGroup_codedGroupOf p₀)
    have hqe := codedGroupElem_eq_of_mem (mem_codedGroup_codedGroupOf q)
    exact hqne (by rw [← hqe, ← hpe, hq_grp, hq2, hp₀_col])

/-- Finset version of Theorem 2: every `(2r + 2)`-symbol erasure pattern `E`
that is not a Case I erasure pattern (`¬ IsCaseIErasure n m r E`) is correctable. -/
theorem theorem2_not_caseI_finset {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) (E : Finset (Fin n × Fin (m + 1))) (hE : E.card = 2 * (n - k) + 2)
    (hnot : ¬ IsCaseIErasure n m (n - k) E) :
    LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
      (E : Set (Fin n × Fin (m + 1))) := by
  let r := n - k
  rw [LinearCode.isCorrectableErasure_iff]
  intro w hw hw0
  have hc : (fun j col ↦ w (j, col)) ∈ gsrcArrayCode (m := m) (a := 1) C_col α :=
    mem_gsrcLinearCode_iff.mp hw
  have hreduce : ∀ e ∈ E, w e = 0 → w = 0 := by
    intro e he hwe
    have hcorr1 := theorem1_finset hmds hfin α (E.erase e)
      (by rw [Finset.card_erase_of_mem he, hE]; omega)
    refine (LinearCode.isCorrectableErasure_iff.mp hcorr1) w hw fun p hp ↦ ?_
    by_cases hpe : p = e
    · exact hpe ▸ hwe
    · exact hw0 p fun hpE ↦ hp (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hpe, hpE⟩))
  by_cases hcase1 : ∀ t : Fin m, (colErasures E (Fin.castAdd 1 t)).card ≤ r
  · have hdata : ∀ (j : Fin n) (t : Fin m), w (j, Fin.castAdd 1 t) = 0 :=
      fun j t ↦ dataCol_eq_zero_of_card_le hmds hfin hc hw0 (hcase1 t) j
    have h0 := array_eq_zero_of_dataCol_eq_zero hc hdata
    ext ⟨j, col⟩
    exact congrFun (congrFun h0 j) col
  · push Not at hcase1
    obtain ⟨ℓ, hℓ⟩ := hcase1
    let c₁ : Fin (m + 1) := Fin.castAdd 1 ℓ
    change r < (colErasures E c₁).card at hℓ
    by_cases hge2 : r + 2 ≤ (colErasures E c₁).card
    · obtain ⟨i₀, hi₀, huniq⟩ := exists_unique_erasure_in_col (s := r + 1) (by omega) hge2
      have hwi₀ : w (i₀, c₁) = 0 :=
        codedGroup_eq_zero_of_unique_erasure hc (mem_codedGroup_codedGroupOf _)
          fun p hp hne ↦ hw0 p (huniq p hp hne)
      exact hreduce (i₀, c₁) (mem_colErasures_iff.mp hi₀) hwi₀
    · have hc₁_card : (E.filter fun p ↦ p.2 = c₁).card = r + 1 := by
        rw [← card_colErasures]
        omega
      by_cases hex_other : ∃ ℓ' : Fin m, ℓ' ≠ ℓ ∧ 1 ≤ (colErasures E (Fin.castAdd 1 ℓ')).card
      · obtain ⟨ℓ', hℓ'ne, hℓ'pos⟩ := hex_other
        have hdisj : Disjoint (E.filter fun p ↦ p.2 = c₁)
            (E.filter fun p ↦ p.2 = Fin.castAdd 1 ℓ') := by
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          have hcol : Fin.castAdd 1 ℓ = Fin.castAdd 1 ℓ' :=
            (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
          exact hℓ'ne (Fin.castAdd_injective m 1 hcol).symm
        have hsum_le : (E.filter fun p ↦ p.2 = c₁).card +
            (E.filter fun p ↦ p.2 = Fin.castAdd 1 ℓ').card ≤ E.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hc₂_le : (colErasures E (Fin.castAdd 1 ℓ')).card ≤ r + 1 := by
          rw [card_colErasures]
          omega
        by_cases hc₂_r : (colErasures E (Fin.castAdd 1 ℓ')).card ≤ r
        · obtain ⟨i', hi'⟩ :=
            Finset.card_pos.mp (by omega : 0 < (colErasures E (Fin.castAdd 1 ℓ')).card)
          have hwi' : w (i', Fin.castAdd 1 ℓ') = 0 :=
            dataCol_eq_zero_of_card_le hmds hfin hc hw0 hc₂_r i'
          exact hreduce (i', Fin.castAdd 1 ℓ') (mem_colErasures_iff.mp hi') hwi'
        · have hc₂_card : (E.filter fun p ↦ p.2 = Fin.castAdd 1 ℓ').card = r + 1 := by
            rw [← card_colErasures]
            omega
          have hc12 : c₁ ≠ Fin.castAdd 1 ℓ' :=
            fun h ↦ hℓ'ne (Fin.castAdd_injective m 1 h).symm
          obtain ⟨p₀, hp₀E, huniq⟩ :=
            exists_unique_erasure_of_not_caseI_twoCols hE hnot hc12 hc₁_card hc₂_card
          have hwp₀ : w p₀ = 0 :=
            codedGroup_eq_zero_of_unique_erasure hc (mem_codedGroup_codedGroupOf p₀)
              fun q hq hne ↦ hw0 q (huniq q hq hne)
          exact hreduce p₀ hp₀E hwp₀
      · push Not at hex_other
        have hpar_eq :
            E.filter (fun p ↦ p.2 = Fin.natAdd m 0) = E.filter (fun p ↦ ¬ p.2 = c₁) := by
          ext p
          simp only [Finset.mem_filter, and_congr_right_iff]
          rcases p with ⟨j, col⟩
          refine Fin.addCases (fun t hpE ↦ ?_) (fun u hpE ↦ ?_) col
          · constructor
            · intro h
              exact absurd h (natAdd_zero_ne_castAdd_one t).symm
            · intro hne
              have ht_ne : t ≠ ℓ := fun h ↦ hne (congrArg (Fin.castAdd 1) h)
              have h0 : (colErasures E (Fin.castAdd 1 t)).card = 0 := by
                have := hex_other t ht_ne
                omega
              have hnot_mem : j ∉ colErasures E (Fin.castAdd 1 t) :=
                (Finset.card_eq_zero.mp h0) ▸ Finset.notMem_empty j
              exact absurd (mem_colErasures_iff.mpr hpE) hnot_mem
          · fin_cases u
            simp [c₁, natAdd_zero_ne_castAdd_one]
        have hc₂_card : (E.filter fun p ↦ p.2 = Fin.natAdd m 0).card = r + 1 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := E) (fun p ↦ p.2 = c₁)
          rw [hpar_eq]
          omega
        obtain ⟨p₀, hp₀E, huniq⟩ := exists_unique_erasure_of_not_caseI_twoCols hE hnot
          (natAdd_zero_ne_castAdd_one ℓ).symm hc₁_card hc₂_card
        have hwp₀ : w p₀ = 0 :=
          codedGroup_eq_zero_of_unique_erasure hc (mem_codedGroup_codedGroupOf p₀)
            fun q hq hne ↦ hw0 q (huniq q hq hne)
        exact hreduce p₀ hp₀E hwp₀

/-- **Theorem 2**: In an `(n, k, m, a = 1)`-GSRC over any field `F` with `(n, k)`
MDS column code `C_col` (`1 ≤ m`, `1 ≤ k`, `k < n`, `m + 1 ≤ n`), every symbol erasure pattern `E`
of size `2 * (n - k) + 2` that is not a Case I pattern is correctable. -/
theorem theorem2_not_caseI {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ} [NeZero n]
    (_hm : 1 ≤ m) (_hk : 1 ≤ k) (_hkn : k < n) (_hmn : m + 1 ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F) (E : Finset (Fin n × Fin (m + 1)))
    (hE : (E : Set (Fin n × Fin (m + 1))).ncard = 2 * (n - k) + 2)
    (hnot : ¬ IsCaseIErasure n m (n - k) E) :
    LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
      (E : Set (Fin n × Fin (m + 1))) := by
  rw [Set.ncard_coe_finset] at hE
  exact theorem2_not_caseI_finset hmds hfin α E hE hnot

/-- **Appendix 1 (`t̂₂ = m`, L731 & L819)**: Any Case I erasure pattern of size `2 * (n - k) + 2`
in which one of the two erased columns is the parity column `Fin.natAdd m 0` is uncorrectable
for every `(n, k)` column code `C_col` (`1 ≤ k < n`). -/
theorem caseI_parityCol_not_correctable {F : Type*} [Field F] {n k m : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hkn : k < n) {C_col : LinearCode F (Fin n)}
    (hfin : Module.finrank F C_col = k) (α : F) {t₁ : Fin m} {G : Finset (Fin n)}
    (hG : G.card = n - k + 1) :
    ¬ LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
      ((G.image (fun j ↦ codedGroupElem n m j (Fin.castAdd 1 t₁)) ∪
        G.image (fun j ↦ codedGroupElem n m j (Fin.natAdd m 0)) :
          Finset (Fin n × Fin (m + 1))) : Set (Fin n × Fin (m + 1))) := by
  classical
  let S₁ : Finset (Fin n) := G.image (fun j ↦ gsrcShiftBack j ((t₁ : ℕ) + 1))
  have hS₁_card : S₁.card = n - k + 1 := by
    rw [Finset.card_image_of_injective _ (gsrcShiftBack_injective ((t₁ : ℕ) + 1)), hG]
  let res : C_col →ₗ[F] ((S₁ᶜ : Set (Fin n)) → F) :=
    (LinearMap.funLeft F F (Subtype.val : (S₁ᶜ : Set (Fin n)) → Fin n)).domRestrict C_col
  have hlt : Module.finrank F ((S₁ᶜ : Set (Fin n)) → F) < Module.finrank F C_col := by
    rw [Module.finrank_fintype_fun_eq_card, hfin]
    have hcard_compl : Fintype.card (S₁ᶜ : Set (Fin n)) = n - S₁.card := by
      have h :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (· ∈ S₁)
      have heq : (Finset.univ.filter (· ∈ (S₁ : Set (Fin n))ᶜ)) =
          Finset.univ.filter (fun x : Fin n ↦ ¬ x ∈ S₁) := by ext; simp
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin, Fintype.card_ofFinset, heq] at h ⊢
      omega
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hv_zero : ∀ i ∉ S₁, v.1 i = 0 := fun i hi ↦ congrFun (hv_ker : res v = 0) ⟨i, hi⟩
  let c : Fin n → (Fin (m + 1) → F) := fun j col ↦
    Fin.addCases (fun t : Fin m ↦ if t = t₁ then v.1 j else 0)
      (fun _ : Fin 1 ↦ v.1 (gsrcShiftBack j ((t₁ : ℕ) + 1))) col
  have hc_mem : c ∈ gsrcArrayCode (m := m) (a := 1) C_col α := by
    rw [mem_gsrcArrayCode_iff]
    refine ⟨fun t ↦ ?_, fun j i ↦ ?_⟩
    · simp only [c, Fin.addCases_left]
      split_ifs with ht
      · exact v.2
      · exact C_col.zero_mem
    · fin_cases i
      simp only [c, Fin.addCases_right, Fin.addCases_left, zero_mul, pow_zero,
        one_mul, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let w := arrayFlattenLinearEquiv F (Fin n) (Fin (m + 1)) c
  have hw_mem : w ∈ gsrcLinearCode (m := m) (a := 1) C_col α :=
    mem_gsrcLinearCode_iff.mpr hc_mem
  have hw_out : ∀ p ∉ ((G.image (fun j ↦ codedGroupElem n m j (Fin.castAdd 1 t₁)) ∪
      G.image (fun j ↦ codedGroupElem n m j (Fin.natAdd m 0)) :
        Finset (Fin n × Fin (m + 1))) : Set (Fin n × Fin (m + 1))), w p = 0 := by
    rintro ⟨j, col⟩
    refine Fin.addCases (fun t hp ↦ ?_) (fun u hp ↦ ?_) col
    · rw [Finset.mem_coe, Finset.mem_union, not_or] at hp
      simp only [w, arrayFlattenLinearEquiv_apply, c, Fin.addCases_left]
      split_ifs with ht
      · subst ht
        refine hv_zero j fun hjS ↦ hp.1 ?_
        rcases Finset.mem_image.mp hjS with ⟨g, hg, rfl⟩
        exact Finset.mem_image.mpr ⟨g, hg, codedGroupElem_castAdd n m g t⟩
      · rfl
    · fin_cases u
      rw [Finset.mem_coe, Finset.mem_union, not_or] at hp
      simp only [w, arrayFlattenLinearEquiv_apply, c, Fin.addCases_right]
      refine hv_zero _ fun hjS ↦ hp.2 ?_
      rcases Finset.mem_image.mp hjS with ⟨g, hg, hgj⟩
      have hg_eq : g = j := gsrcShiftBack_injective ((t₁ : ℕ) + 1) hgj
      subst hg_eq
      exact Finset.mem_image.mpr ⟨g, hg, codedGroupElem_natAdd n m g⟩
  intro hcorr
  apply hv_ne
  ext i
  simpa [w, arrayFlattenLinearEquiv_apply, c] using
    congrFun ((LinearCode.isCorrectableErasure_iff.mp hcorr) w hw_mem hw_out)
      (i, Fin.castAdd 1 t₁)

end Theorem2AndCaseI

/-! ### Appendix 1: Determinant characterization and cofactor expansion (`t̂₁ < t̂₂ < m`) -/

section Appendix1Determinant

/-- The `r × (r + 1)` Vandermonde submatrix `A` from Appendix 1 (`\label{app.1}`, L746) with
entries `A_{i, u} = α^{i * l_u}` for `i : Fin r` and `u : Fin (r + 1)`. -/
@[expose] def caseIA {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l : Fin (r + 1) → Fin n) : Matrix (Fin r) (Fin (r + 1)) F :=
  Matrix.of fun (i : Fin r) (u : Fin (r + 1)) ↦ α ^ ((i : ℕ) * (l u : ℕ))

/-- Defining formula for `caseIA`. -/
theorem caseIA_def {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ) (l : Fin (r + 1) → Fin n) :
    caseIA α r l = Matrix.of fun (i : Fin r) (u : Fin (r + 1)) ↦ α ^ ((i : ℕ) * (l u : ℕ)) :=
  rfl

@[simp, grind =]
theorem caseIA_apply {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ) (l : Fin (r + 1) → Fin n)
    (i : Fin r) (u : Fin (r + 1)) :
    caseIA α r l i u = α ^ ((i : ℕ) * (l u : ℕ)) :=
  rfl

/-- The `r × (r + 1)` Vandermonde submatrix `B` from Appendix 1 (`\label{app.1}`, L774) with
entries `B_{i, u} = α^{i * l'_u}` for `i : Fin r` and `u : Fin (r + 1)`. -/
@[expose] def caseIB {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l' : Fin (r + 1) → Fin n) : Matrix (Fin r) (Fin (r + 1)) F :=
  Matrix.of fun (i : Fin r) (u : Fin (r + 1)) ↦ α ^ ((i : ℕ) * (l' u : ℕ))

/-- Defining formula for `caseIB`. -/
theorem caseIB_def {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ) (l' : Fin (r + 1) → Fin n) :
    caseIB α r l' = Matrix.of fun (i : Fin r) (u : Fin (r + 1)) ↦ α ^ ((i : ℕ) * (l' u : ℕ)) :=
  rfl

@[simp, grind =]
theorem caseIB_apply {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ) (l' : Fin (r + 1) → Fin n)
    (i : Fin r) (u : Fin (r + 1)) :
    caseIB α r l' i u = α ^ ((i : ℕ) * (l' u : ℕ)) :=
  rfl

/-- The `(r + 1) × (r + 1)` matrix `[A; B_j]` obtained by stacking `caseIA α r l` above row `j`
of `caseIB α r l'`, reindexed by `finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)`. -/
@[expose] def caseIStacked {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  (Matrix.fromRows (caseIA α r l)
    (Matrix.of fun (_ : Fin 1) (u : Fin (r + 1)) ↦ caseIB α r l' j u)).reindex
    finSumFinEquiv (Equiv.refl (Fin (r + 1)))

/-- The `(3r + 1) × (2r + 2)` reduced parity-check matrix `Q` from Eq. (7) (`\label{eq.7}`, L767)
of Appendix 1. -/
@[expose] def caseIQ {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) :
    Matrix ((Fin r ⊕ Fin r) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) F :=
  Matrix.fromBlocks
    (Matrix.fromRows (caseIA α r l) 0) (Matrix.fromRows 0 (caseIB α r l')) 1 1

/-- Defining formula for `caseIQ`. -/
theorem caseIQ_def {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) :
    caseIQ α r l l' =
      Matrix.fromBlocks
        (Matrix.fromRows (caseIA α r l) 0) (Matrix.fromRows 0 (caseIB α r l')) 1 1 :=
  rfl

/-- The `(2r + 2) × (2r + 2)` square matrix `Q_j` from Appendix 1 (`\label{app.1}`, L790),
retaining row `j : Fin r` (`j + 1` in 1-based indexing) of `B`. -/
@[expose] def caseIQj {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) :
    Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) F :=
  Matrix.fromBlocks
    ((Matrix.fromRows (caseIA α r l) (0 : Matrix (Fin 1) (Fin (r + 1)) F)).reindex
      finSumFinEquiv (Equiv.refl (Fin (r + 1))))
    ((Matrix.fromRows (0 : Matrix (Fin r) (Fin (r + 1)) F)
        (Matrix.of fun (_ : Fin 1) (u : Fin (r + 1)) ↦ caseIB α r l' j u)).reindex
      finSumFinEquiv (Equiv.refl (Fin (r + 1))))
    1 1

/-- Defining formula for `caseIQj`. -/
theorem caseIQj_def {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) :
    caseIQj α r l l' j =
      Matrix.fromBlocks
        ((Matrix.fromRows (caseIA α r l) (0 : Matrix (Fin 1) (Fin (r + 1)) F)).reindex
          finSumFinEquiv (Equiv.refl (Fin (r + 1))))
        ((Matrix.fromRows (0 : Matrix (Fin r) (Fin (r + 1)) F)
            (Matrix.of fun (_ : Fin 1) (u : Fin (r + 1)) ↦ caseIB α r l' j u)).reindex
          finSumFinEquiv (Equiv.refl (Fin (r + 1))))
        1 1 :=
  rfl

private lemma caseIStacked_last {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) (u : Fin (r + 1)) :
    caseIStacked α r l l' j (Fin.last r) u = α ^ ((j : ℕ) * (l' u : ℕ)) := by
  have hfin : finSumFinEquiv.symm (Fin.last r) = Sum.inr 0 :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
  simp [caseIStacked, hfin]

private lemma caseIStacked_castSucc {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) (i : Fin r) (u : Fin (r + 1)) :
    caseIStacked α r l l' j i.castSucc u = α ^ ((i : ℕ) * (l u : ℕ)) := by
  have hfin : finSumFinEquiv.symm i.castSucc = Sum.inl i :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
  simp [caseIStacked, hfin]

/-- Determinant identity `(caseIQj α r l l' j).det = -(caseIStacked α r l l' j).det`, correcting
the overall sign in Appendix 1 via `Matrix.det_fromBlocks_one₂₂`. -/
theorem det_caseIQj_eq_neg_det_stacked {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) :
    (caseIQj α r l l' j).det = -(caseIStacked α r l l' j).det := by
  rw [caseIQj_def, Matrix.det_fromBlocks_one₂₂, Matrix.mul_one]
  have hsub :
      (Matrix.fromRows (caseIA α r l) (0 : Matrix (Fin 1) (Fin (r + 1)) F)).reindex
        finSumFinEquiv (Equiv.refl (Fin (r + 1))) -
      (Matrix.fromRows (0 : Matrix (Fin r) (Fin (r + 1)) F)
        (Matrix.of fun (_ : Fin 1) (u : Fin (r + 1)) ↦ caseIB α r l' j u)).reindex
        finSumFinEquiv (Equiv.refl (Fin (r + 1))) =
      (caseIStacked α r l l' j).updateRow (Fin.last r)
        ((-1 : F) • (caseIStacked α r l l' j) (Fin.last r)) := by
    ext row col
    refine Fin.lastCases ?_ (fun i ↦ ?_) row
    · have hfin : finSumFinEquiv.symm (Fin.last r) = Sum.inr 0 :=
        finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
      simp [caseIStacked, hfin]
    · have hfin : finSumFinEquiv.symm i.castSucc = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
      simp [caseIStacked, hfin]
  rw [hsub, Matrix.det_updateRow_smul]
  simp

/-- For `j = 0` (`j = 1` in 1-based indexing), `caseIQj α r l l' 0` is always singular when `1 ≤ r`,
since row `0` of `A` and row `0` of `B` are both the all-ones vector `(1, …, 1)`. -/
theorem caseIQj_zero_det {F : Type*} [CommRing F] {n : ℕ} (α : F) {r : ℕ} (hr : 1 ≤ r)
    (l l' : Fin (r + 1) → Fin n) :
    (caseIQj α r l l' ⟨0, hr⟩).det = 0 := by
  rw [det_caseIQj_eq_neg_det_stacked, neg_eq_zero]
  refine Matrix.det_zero_of_row_eq (i := (⟨0, hr⟩ : Fin r).castSucc) (j := Fin.last r)
    (Fin.castSucc_ne_last _) ?_
  ext u
  rw [caseIStacked_castSucc, caseIStacked_last]
  simp

private lemma linearIndependent_caseIA_row {F : Type*} [Field F] {n : ℕ} {α : F}
    (hinj : Function.Injective (fun j : Fin n ↦ α ^ (j : ℕ))) {r : ℕ}
    {l : Fin (r + 1) → Fin n} (hl : Function.Injective l) :
    LinearIndependent F (caseIA α r l).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let V : Matrix (Fin r) (Fin r) F :=
    Matrix.vandermonde fun s : Fin r ↦ α ^ (l s.castSucc : ℕ)
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro s₁ s₂ h
    exact Fin.castSucc_injective r (hl (hinj h))
  have hVg : V *ᵥ g = 0 := by
    ext s
    have hs := congrFun hg s.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply,
      caseIA_apply] at hs
    rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply, ← hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [V, Matrix.row_apply, Matrix.vandermonde_apply, ← pow_mul, mul_comm]
  have hinjV : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV_det))
  exact fun i ↦ congrFun (hinjV (hVg.trans (Matrix.mulVec_zero V).symm)) i

private def caseIDataErasureSet {n m r : ℕ} (t₁ t₂ : Fin m)
    (l l' : Fin (r + 1) → Fin n) : Finset (Fin n × Fin (m + 1)) :=
  (Finset.univ.image fun u : Fin (r + 1) ↦ (l u, Fin.castAdd 1 t₁)) ∪
    (Finset.univ.image fun u : Fin (r + 1) ↦ (l' u, Fin.castAdd 1 t₂))

private lemma parity_notMem_caseIDataErasureSet {n m r : ℕ} (t₁ t₂ : Fin m)
    (l l' : Fin (r + 1) → Fin n) (j : Fin n) :
    (j, Fin.natAdd m 0) ∉ (caseIDataErasureSet t₁ t₂ l l' : Set (Fin n × Fin (m + 1))) := by
  rw [Finset.mem_coe, caseIDataErasureSet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩)
  · exact natAdd_zero_ne_castAdd_one t₁ (congrArg Prod.snd hu).symm
  · exact natAdd_zero_ne_castAdd_one t₂ (congrArg Prod.snd hu).symm

private lemma otherCol_notMem_caseIDataErasureSet {n m r : ℕ} {t₁ t₂ t : Fin m}
    (ht1 : t ≠ t₁) (ht2 : t ≠ t₂) (l l' : Fin (r + 1) → Fin n) (j : Fin n) :
    (j, Fin.castAdd 1 t) ∉ (caseIDataErasureSet t₁ t₂ l l' : Set (Fin n × Fin (m + 1))) := by
  rw [Finset.mem_coe, caseIDataErasureSet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩)
  · exact ht1 (Fin.castAdd_injective m 1 (congrArg Prod.snd hu)).symm
  · exact ht2 (Fin.castAdd_injective m 1 (congrArg Prod.snd hu)).symm

private lemma leftCol_notMem_caseIDataErasureSet_of_forall_ne {n m r : ℕ} {t₁ t₂ : Fin m}
    (ht12 : t₁ < t₂) {l l' : Fin (r + 1) → Fin n} {j : Fin n} (hj : ∀ u, l u ≠ j) :
    (j, Fin.castAdd 1 t₁) ∉ (caseIDataErasureSet t₁ t₂ l l' : Set (Fin n × Fin (m + 1))) := by
  rw [Finset.mem_coe, caseIDataErasureSet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩)
  · exact hj u (congrArg Prod.fst hu)
  · exact Fin.ne_of_gt ht12 (Fin.castAdd_injective m 1 (congrArg Prod.snd hu))

private lemma rightCol_notMem_caseIDataErasureSet_of_forall_ne {n m r : ℕ} {t₁ t₂ : Fin m}
    (ht12 : t₁ < t₂) {l l' : Fin (r + 1) → Fin n} {j : Fin n} (hj' : ∀ u, l' u ≠ j) :
    (j, Fin.castAdd 1 t₂) ∉ (caseIDataErasureSet t₁ t₂ l l' : Set (Fin n × Fin (m + 1))) := by
  rw [Finset.mem_coe, caseIDataErasureSet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩)
  · exact Fin.ne_of_lt ht12 (Fin.castAdd_injective m 1 (congrArg Prod.snd hu))
  · exact hj' u (congrArg Prod.fst hu)

/-- **Appendix 1 (`\label{app.1}`, L782–817)**: For a Case I erasure pattern in two distinct data
columns `t₁ < t₂ < m` of an `(n, n - r, m, a = 1)` Vandermonde GSRC (`1 ≤ r`, `r < n`), the
pattern is correctable if and only if `∃ j : Fin r, (caseIQj α r l l' j).det ≠ 0`. -/
theorem isCorrectableErasure_caseI_iff_exists_det_ne_zero {F : Type*} [Field F] {n m r : ℕ}
    [NeZero n] {α : F} (hinj : Function.Injective (fun j : Fin n ↦ α ^ (j : ℕ)))
    (_hr1 : 1 ≤ r) (_hrn : r < n) {t₁ t₂ : Fin m} (ht12 : t₁ < t₂)
    {l : Fin (r + 1) → Fin n} (hl : Function.Injective l) :
    let l' : Fin (r + 1) → Fin n := fun u ↦ gsrcShiftBack (l u) ((t₂ : ℕ) - (t₁ : ℕ))
    let G : Finset (Fin n) := Finset.univ.image fun u : Fin (r + 1) ↦
      gsrcShiftFwd (l u) ((t₁ : ℕ) + 1)
    let E : Finset (Fin n × Fin (m + 1)) :=
      G.image (fun j ↦ codedGroupElem n m j (Fin.castAdd 1 t₁)) ∪
        G.image (fun j ↦ codedGroupElem n m j (Fin.castAdd 1 t₂))
    LinearCode.IsCorrectableErasure
      (gsrcLinearCode (m := m) (a := 1) (vandermondeColCode α r n) α)
      (E : Set (Fin n × Fin (m + 1))) ↔
      ∃ j : Fin r, (caseIQj α r l l' j).det ≠ 0 := by
  intro l' G E
  have hl' : Function.Injective l' := (gsrcShiftBack_injective ((t₂ : ℕ) - (t₁ : ℕ))).comp hl
  have hshift_l' : ∀ u : Fin (r + 1),
      gsrcShiftBack (gsrcShiftFwd (l u) ((t₁ : ℕ) + 1)) ((t₂ : ℕ) + 1) = l' u := by
    intro u
    have hsplit : (t₂ : ℕ) + 1 = ((t₁ : ℕ) + 1) + ((t₂ : ℕ) - (t₁ : ℕ)) := by omega
    rw [hsplit, gsrcShiftBack_add, gsrcShiftBack_gsrcShiftFwd]
  have hE_eq : E = caseIDataErasureSet t₁ t₂ l l' := by
    ext p
    simp only [E, G, caseIDataErasureSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, exists_exists_eq_and, codedGroupElem_castAdd, gsrcShiftBack_gsrcShiftFwd,
      hshift_l']
  have hker_iff :
      LinearCode.IsCorrectableErasure
        (gsrcLinearCode (m := m) (a := 1) (vandermondeColCode α r n) α)
        (E : Set (Fin n × Fin (m + 1))) ↔
        ∀ x : Fin (r + 1) → F, caseIA α r l *ᵥ x = 0 → caseIB α r l' *ᵥ x = 0 → x = 0 := by
    rw [LinearCode.isCorrectableErasure_iff]
    constructor
    · intro hcorr x hAx hBx
      let c : Fin n → (Fin (m + 1) → F) := fun j col ↦
        Fin.addCases (fun t : Fin m ↦
          if ht1 : t = t₁ then
            if hj : ∃ u : Fin (r + 1), l u = j then x hj.choose else 0
          else if ht2 : t = t₂ then
            if hj' : ∃ u : Fin (r + 1), l' u = j then -x hj'.choose else 0
          else 0)
          (fun _ : Fin 1 ↦ 0) col
      have hc_t₁ : ∀ u : Fin (r + 1), c (l u) (Fin.castAdd 1 t₁) = x u := by
        intro u
        simp only [c, Fin.addCases_left, ↓reduceDIte]
        split_ifs with h2
        · exact congrArg x (hl h2.choose_spec)
        · exact absurd ⟨u, rfl⟩ h2
      have hc_t₂ : ∀ u : Fin (r + 1), c (l' u) (Fin.castAdd 1 t₂) = -x u := by
        intro u
        simp only [c, Fin.addCases_left, Fin.ne_of_gt ht12, ↓reduceDIte]
        split_ifs with h3
        · exact congrArg (fun v ↦ -x v) (hl' h3.choose_spec)
        · exact absurd ⟨u, rfl⟩ h3
      have hc_out : ∀ (j : Fin n) (col : Fin (m + 1)),
          (j, col) ∉ (E : Set (Fin n × Fin (m + 1))) → c j col = 0 := by
        intro j col
        rw [hE_eq]
        refine Fin.addCases (fun t hp ↦ ?_) (fun _ _ ↦ by simp [c]) col
        simp only [c, Fin.addCases_left]
        split_ifs with ht1 hhex1 ht2 hhex2
        · subst ht1; rcases hhex1 with ⟨u, rfl⟩
          exact absurd (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))) hp
        · rfl
        · subst ht2; rcases hhex2 with ⟨u, rfl⟩
          exact absurd (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))) hp
        · rfl
        · rfl
      have hc_mem : c ∈ gsrcArrayCode (m := m) (a := 1) (vandermondeColCode α r n) α := by
        rw [mem_gsrcArrayCode_iff]
        refine ⟨fun t ↦ ?_, fun j i ↦ ?_⟩
        · rw [vandermondeColCode_def, Matrix.mem_checkedBy_iff]
          ext row
          rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
          simp only [Matrix.row_apply]
          by_cases ht1 : t = t₁
          · subst ht1
            have hsum_eq : ∑ j : Fin n, vandermondeParityMatrix α r n row j *
                c j (Fin.castAdd 1 t) =
                ∑ u : Fin (r + 1), caseIA α r l row u * x u := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image l))]
              · rw [Finset.sum_image (fun u _ v _ huv ↦ hl huv)]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [hc_t₁ u, vandermondeParityMatrix_apply, caseIA_apply]
              · intro j _ hj
                have hj' : ∀ u, l u ≠ j :=
                  fun u hu ↦ hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
                rw [hc_out j _ (hE_eq ▸ leftCol_notMem_caseIDataErasureSet_of_forall_ne ht12 hj'),
                  mul_zero]
            rw [hsum_eq]
            exact congrFun hAx row
          · by_cases ht2 : t = t₂
            · subst ht2
              have hsum_eq : ∑ j : Fin n, vandermondeParityMatrix α r n row j *
                  c j (Fin.castAdd 1 t) =
                  -(∑ u : Fin (r + 1), caseIB α r l' row u * x u) := by
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image l')),
                  ← Finset.sum_neg_distrib]
                · rw [Finset.sum_image (fun u _ v _ huv ↦ hl' huv)]
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [hc_t₂ u, vandermondeParityMatrix_apply, caseIB_apply, mul_neg]
                · intro j _ hj
                  have hj' : ∀ u, l' u ≠ j :=
                    fun u hu ↦ hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
                  rw [hc_out j _
                    (hE_eq ▸ rightCol_notMem_caseIDataErasureSet_of_forall_ne ht12 hj'), mul_zero]
              have hBx_row : ∑ u : Fin (r + 1), caseIB α r l' row u * x u = 0 := congrFun hBx row
              rw [hsum_eq, hBx_row, neg_zero]
            · refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [hc_out j _ (hE_eq ▸ otherCol_notMem_caseIDataErasureSet ht1 ht2 l l' j), mul_zero]
        · fin_cases i
          have hpar0 : c j (Fin.natAdd m 0) = 0 :=
            hc_out j (Fin.natAdd m 0) (hE_eq ▸ parity_notMem_caseIDataErasureSet t₁ t₂ l l' j)
          change c j (Fin.natAdd m 0) = _
          rw [hpar0]
          simp only [zero_mul, pow_zero, one_mul, add_zero]
          have hne_t : t₁ ≠ t₂ := Fin.ne_of_lt ht12
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₁),
            ← Finset.add_sum_erase (Finset.univ.erase t₁) _
              (Finset.mem_erase.mpr ⟨hne_t.symm, Finset.mem_univ t₂⟩)]
          have hrest : ∑ t ∈ (Finset.univ.erase t₁).erase t₂,
              c (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd 1 t) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have ht2' : t ≠ t₂ := (Finset.mem_erase.mp ht).1
            have ht1' : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            exact hc_out (gsrcShiftBack j ((t : ℕ) + 1)) (Fin.castAdd 1 t)
              (hE_eq ▸ otherCol_notMem_caseIDataErasureSet ht1' ht2' l l' _)
          rw [hrest, add_zero]
          by_cases hj : ∃ u : Fin (r + 1), gsrcShiftBack j ((t₁ : ℕ) + 1) = l u
          · rcases hj with ⟨u, hu⟩
            have hj2 : gsrcShiftBack j ((t₂ : ℕ) + 1) = l' u := by
              have hsplit : (t₂ : ℕ) + 1 = ((t₁ : ℕ) + 1) + ((t₂ : ℕ) - (t₁ : ℕ)) := by omega
              rw [hsplit, gsrcShiftBack_add, hu]
            rw [hu, hj2, hc_t₁ u, hc_t₂ u, add_neg_cancel]
          · push Not at hj
            have hj2 : ∀ u : Fin (r + 1), gsrcShiftBack j ((t₂ : ℕ) + 1) ≠ l' u := by
              intro u hu
              have hsplit : (t₂ : ℕ) + 1 = ((t₁ : ℕ) + 1) + ((t₂ : ℕ) - (t₁ : ℕ)) := by omega
              rw [hsplit, gsrcShiftBack_add] at hu
              exact hj u (gsrcShiftBack_injective ((t₂ : ℕ) - (t₁ : ℕ)) hu)
            have h10 : c (gsrcShiftBack j ((t₁ : ℕ) + 1)) (Fin.castAdd 1 t₁) = 0 :=
              hc_out (gsrcShiftBack j ((t₁ : ℕ) + 1)) (Fin.castAdd 1 t₁)
                (hE_eq ▸ leftCol_notMem_caseIDataErasureSet_of_forall_ne ht12
                  fun u ↦ (hj u).symm)
            have h20 : c (gsrcShiftBack j ((t₂ : ℕ) + 1)) (Fin.castAdd 1 t₂) = 0 :=
              hc_out (gsrcShiftBack j ((t₂ : ℕ) + 1)) (Fin.castAdd 1 t₂)
                (hE_eq ▸ rightCol_notMem_caseIDataErasureSet_of_forall_ne ht12
                  fun u ↦ (hj2 u).symm)
            rw [h10, h20, add_zero]
      let w := arrayFlattenLinearEquiv F (Fin n) (Fin (m + 1)) c
      have hw0 : w = 0 := hcorr w (mem_gsrcLinearCode_iff.mpr hc_mem) fun p hp ↦ hc_out p.1 p.2 hp
      ext u
      have h0 := congrFun hw0 (l u, Fin.castAdd 1 t₁)
      simpa [w, arrayFlattenLinearEquiv_apply, hc_t₁ u] using h0
    · intro hker w hw hw0
      have hc : (fun j col ↦ w (j, col)) ∈
          gsrcArrayCode (m := m) (a := 1) (vandermondeColCode α r n) α :=
        mem_gsrcLinearCode_iff.mp hw
      let x₁ : Fin (r + 1) → F := fun u ↦ w (l u, Fin.castAdd 1 t₁)
      let x₂ : Fin (r + 1) → F := fun u ↦ w (l' u, Fin.castAdd 1 t₂)
      have hx₁₂ : ∀ u : Fin (r + 1), x₂ u = -x₁ u := by
        intro u
        let g := gsrcShiftFwd (l u) ((t₁ : ℕ) + 1)
        have hpar := mem_gsrcArrayCode_parity hc g (0 : Fin 1)
        have hpar0 : w (g, Fin.natAdd m 0) = 0 :=
          hw0 (g, Fin.natAdd m 0) (hE_eq ▸ parity_notMem_caseIDataErasureSet t₁ t₂ l l' g)
        change w (g, Fin.natAdd m 0) = _ at hpar
        rw [hpar0] at hpar
        simp only [Fin.val_zero, zero_mul, pow_zero, one_mul, add_zero] at hpar
        have hne_t : t₁ ≠ t₂ := Fin.ne_of_lt ht12
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₁),
          ← Finset.add_sum_erase (Finset.univ.erase t₁) _
            (Finset.mem_erase.mpr ⟨hne_t.symm, Finset.mem_univ t₂⟩)] at hpar
        have hrest : ∑ t ∈ (Finset.univ.erase t₁).erase t₂,
            w (gsrcShiftBack g ((t : ℕ) + 1), Fin.castAdd 1 t) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have ht2' : t ≠ t₂ := (Finset.mem_erase.mp ht).1
          have ht1' : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          exact hw0 (gsrcShiftBack g ((t : ℕ) + 1), Fin.castAdd 1 t)
            (hE_eq ▸ otherCol_notMem_caseIDataErasureSet ht1' ht2' l l' _)
        rw [hrest, add_zero] at hpar
        have hg1 : gsrcShiftBack g ((t₁ : ℕ) + 1) = l u := gsrcShiftBack_gsrcShiftFwd _ _
        have hg2 : gsrcShiftBack g ((t₂ : ℕ) + 1) = l' u := hshift_l' u
        change 0 = w (gsrcShiftBack g ((t₁ : ℕ) + 1), Fin.castAdd 1 t₁) +
          w (gsrcShiftBack g ((t₂ : ℕ) + 1), Fin.castAdd 1 t₂) at hpar
        rw [hg1, hg2] at hpar
        linear_combination -hpar
      have hAx₁ : caseIA α r l *ᵥ x₁ = 0 := by
        ext row
        have hcol1 := mem_gsrcArrayCode_col hc t₁
        rw [vandermondeColCode_def, Matrix.mem_checkedBy_iff] at hcol1
        have hcol := congrFun hcol1 row
        rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply] at hcol ⊢
        simp only [Matrix.row_apply] at hcol ⊢
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image l))] at hcol
        · rw [Finset.sum_image (fun u _ v _ huv ↦ hl huv)] at hcol
          refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hcol
          rw [vandermondeParityMatrix_apply, caseIA_apply]
        · intro j _ hj
          have hj' : ∀ u, l u ≠ j :=
            fun u hu ↦ hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
          rw [hw0 _ (hE_eq ▸ leftCol_notMem_caseIDataErasureSet_of_forall_ne ht12 hj'), mul_zero]
      have hBx₁ : caseIB α r l' *ᵥ x₁ = 0 := by
        ext row
        have hcol2 := mem_gsrcArrayCode_col hc t₂
        rw [vandermondeColCode_def, Matrix.mem_checkedBy_iff] at hcol2
        have hcol := congrFun hcol2 row
        rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply] at hcol ⊢
        simp only [Matrix.row_apply] at hcol ⊢
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image l'))] at hcol
        · rw [Finset.sum_image (fun u _ v _ huv ↦ hl' huv)] at hcol
          have hneg : ∑ u : Fin (r + 1), caseIB α r l' row u * (-x₁ u) = 0 := by
            refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hcol
            rw [vandermondeParityMatrix_apply, caseIB_apply, ← hx₁₂ u]
          simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hneg
          exact hneg
        · intro j _ hj
          have hj' : ∀ u, l' u ≠ j :=
            fun u hu ↦ hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
          rw [hw0 _ (hE_eq ▸ rightCol_notMem_caseIDataErasureSet_of_forall_ne ht12 hj'), mul_zero]
      have hx₁0 : x₁ = 0 := hker x₁ hAx₁ hBx₁
      ext ⟨j, col⟩
      by_cases hpE : (j, col) ∈ (E : Set (Fin n × Fin (m + 1)))
      · rw [Finset.mem_coe, hE_eq, caseIDataErasureSet, Finset.mem_union,
          Finset.mem_image, Finset.mem_image] at hpE
        rcases hpE with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
        · cases hu
          exact congrFun hx₁0 u
        · cases hu
          change x₂ u = 0
          simp [hx₁₂ u, hx₁0]
      · exact hw0 (j, col) hpE
  rw [hker_iff]
  have hliA : LinearIndependent F (caseIA α r l).row := linearIndependent_caseIA_row hinj hl
  have hrkA : (caseIA α r l).rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hliA, Fintype.card_fin]
  have hdim_ker : Module.finrank F (LinearMap.ker (caseIA α r l).mulVecLin) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (caseIA α r l).mulVecLin
    change (caseIA α r l).rank + Module.finrank F (LinearMap.ker (caseIA α r l).mulVecLin) = _
      at hsum
    rw [hrkA, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    omega
  have hker_ne : LinearMap.ker (caseIA α r l).mulVecLin ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim_ker
    omega
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hspan : ∀ y ∈ LinearMap.ker (caseIA α r l).mulVecLin, ∃ c : F, c • x₀ = y := by
    have h1 := (finrank_eq_one_iff_of_ne_zero'
      (⟨x₀, hx₀_ker⟩ : LinearMap.ker (caseIA α r l).mulVecLin)
      (fun h ↦ hx₀_ne (congrArg Subtype.val h))).mp hdim_ker
    intro y hy
    obtain ⟨c, hc⟩ := h1 ⟨y, hy⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  constructor
  · intro h0
    have hx₀_not_B : caseIB α r l' *ᵥ x₀ ≠ 0 := by
      intro hBx₀
      exact hx₀_ne (h0 x₀ hx₀_ker hBx₀)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx₀_not_B
    refine ⟨j, ?_⟩
    rw [det_caseIQj_eq_neg_det_stacked, neg_ne_zero]
    intro hdet0
    let Mj := caseIStacked α r l l' j
    have hnot_inj : ¬ Function.Injective Mj.mulVec := by
      intro hinjM
      exact ((Matrix.isUnit_iff_isUnit_det Mj).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinjM)).ne_zero hdet0
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨y₁, y₂, hMy, hyne⟩ := hnot_inj
    have hy_ker_M : Mj *ᵥ (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub, hMy, sub_self]
    have hy_ker_A : y₁ - y₂ ∈ LinearMap.ker (caseIA α r l).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hi := congrFun hy_ker_M i.castSucc
      simpa [Mj, Matrix.mulVec_apply, dotProduct, caseIStacked_castSucc] using hi
    obtain ⟨c, hc_eq⟩ := hspan (y₁ - y₂) hy_ker_A
    have hrow : (Mj *ᵥ (y₁ - y₂)) (Fin.last r) = 0 := congrFun hy_ker_M (Fin.last r)
    rw [← hc_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hrow
    have hlast_eq : (Mj *ᵥ x₀) (Fin.last r) = (caseIB α r l' *ᵥ x₀) j := by
      simp [Mj, Matrix.mulVec_apply, dotProduct, caseIStacked_last]
    rw [hlast_eq] at hrow
    have hc0 : c = 0 := (mul_eq_zero.mp hrow).resolve_right hj
    rw [hc0, zero_smul] at hc_eq
    exact hyne (sub_eq_zero.mp hc_eq.symm)
  · rintro ⟨j, hdet⟩ x hAx hBx
    rw [det_caseIQj_eq_neg_det_stacked, neg_ne_zero] at hdet
    let Mj := caseIStacked α r l l' j
    have hinjM : Function.Injective Mj.mulVec :=
      Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det Mj).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hMx : Mj *ᵥ x = 0 := by
      ext row
      refine Fin.lastCases ?_ (fun i ↦ ?_) row
      · have hj := congrFun hBx j
        simpa [Mj, Matrix.mulVec_apply, dotProduct, caseIStacked_last] using hj
      · have hi := congrFun hAx i
        simpa [Mj, Matrix.mulVec_apply, dotProduct, caseIStacked_castSucc] using hi
    exact hinjM (hMx.trans (Matrix.mulVec_zero Mj).symm)

/-- **True cofactor expansion of `det [A; B_j]` (correcting Eq. (815) of Appendix 1)**:
`det [A; B_j]` equals the alternating cofactor sum
`∑ u : Fin (r + 1), (-1)^(r + u) * α^(j * l'_u) * ∏_{s < v, s ≠ u, v ≠ u} (α^{l_v} - α^{l_s})`. -/
theorem det_caseI_vandermonde_eq {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) :
    (caseIStacked α r l l' j).det =
      ∑ u : Fin (r + 1),
        (-1 : F) ^ (r + (u : ℕ)) * α ^ ((j : ℕ) * (l' u : ℕ)) *
          ∏ s : Fin r, ∏ v ∈ Finset.Ioi s,
            (α ^ (l (u.succAbove v) : ℕ) - α ^ (l (u.succAbove s) : ℕ)) := by
  let M := caseIStacked α r l l' j
  let σ : Equiv.Perm (Fin (r + 1)) := (Fin.last r).cycleRange.symm
  have hperm := Matrix.det_permute σ M
  have hsign : (Equiv.Perm.sign σ : F) = (-1 : F) ^ r := by
    simp [σ]
  have hM'_det : (M.submatrix σ id).det =
      ∑ u : Fin (r + 1),
        (-1 : F) ^ (u : ℕ) * α ^ ((j : ℕ) * (l' u : ℕ)) *
          ∏ s : Fin r, ∏ v ∈ Finset.Ioi s,
            (α ^ (l (u.succAbove v) : ℕ) - α ^ (l (u.succAbove s) : ℕ)) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hrow0 : (M.submatrix σ id) 0 u = α ^ ((j : ℕ) * (l' u : ℕ)) := by
      simp only [Matrix.submatrix_apply, id_eq, σ, Fin.cycleRange_symm_zero]
      exact caseIStacked_last α r l l' j u
    have hsub : ((M.submatrix σ id).submatrix Fin.succ u.succAbove) =
        (Matrix.vandermonde fun s : Fin r ↦ α ^ (l (u.succAbove s) : ℕ))ᵀ := by
      ext i s
      simp only [Matrix.submatrix_apply, id_eq, σ, Fin.cycleRange_symm_succ,
        Fin.succAbove_last_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, M,
        caseIStacked_castSucc, ← pow_mul, mul_comm]
    rw [hrow0, hsub, Matrix.det_transpose, Matrix.det_vandermonde]
  have hmul : (-1 : F) ^ r * ((-1 : F) ^ r * M.det) = M.det := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← hmul, ← hsign, ← hperm, hM'_det, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hsign, pow_add]
  ring

/-- The unsigned cofactor sum written in Eq. (815) of Appendix 1 (omitting the alternating
cofactor signs `(-1)^(r + u)`). -/
@[expose] def l815UnsignedCofactorSum {F : Type*} [CommRing F] {n : ℕ} (α : F) (r : ℕ)
    (l l' : Fin (r + 1) → Fin n) (j : Fin r) : F :=
  ∑ u : Fin (r + 1),
    α ^ ((j : ℕ) * (l' u : ℕ)) *
      ∏ s : Fin r, ∏ v ∈ Finset.Ioi s,
        (α ^ (l (u.succAbove s) : ℕ) - α ^ (l (u.succAbove v) : ℕ))

/-- Concrete counterexample (`F = ZMod 5`, `α = 2`, `n = 4`, `k = 2`, `r = 2`, `m = 2`,
`t₁ = 0`, `t₂ = 1`, `G = {1, 2, 3}`, `j = 1`) showing that the unsigned sum in Eq. (815) of
Appendix 1 evaluates to `4 ≠ 0` whereas the true determinant of `[A; B_1]` is `0`. -/
theorem l815_unsigned_sum_ne_det_counterexample :
    let α : ZMod 5 := 2
    let l : Fin 3 → Fin 4 := ![0, 1, 2]
    let l' : Fin 3 → Fin 4 := fun u ↦ gsrcShiftBack (l u) 1
    (caseIStacked α 2 l l' 1).det = 0 ∧
      l815UnsignedCofactorSum α 2 l l' 1 = 4 ∧
      (4 : ZMod 5) ≠ 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [det_caseI_vandermonde_eq]
    simp only [gsrcShiftBack_def]
    decide
  · simp only [l815UnsignedCofactorSum, gsrcShiftBack_def]
    decide

end Appendix1Determinant

/-! ### Corollary 3: Recovery probability bound for `2r + 2` erasures -/

section Corollary3

private def caseIParamMap (n m : ℕ) [NeZero n] :
    Finset (Fin (m + 1)) × Finset (Fin n) → Finset (Fin n × Fin (m + 1)) :=
  fun ⟨P, G⟩ ↦ P.biUnion fun c ↦ G.image fun j ↦ codedGroupElem n m j c

private lemma caseIErasure_subset_image (n m r : ℕ) [NeZero n]
    [DecidablePred (IsCaseIErasure n m r)] :
    (Finset.univ : Finset (Finset (Fin n × Fin (m + 1)))).filter (IsCaseIErasure n m r) ⊆
      (((Finset.univ : Finset (Fin (m + 1))).powersetCard 2) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (r + 1))).image (caseIParamMap n m) := by
  intro E hE
  obtain ⟨c₁, c₂, G, hc12, hG, rfl⟩ :=
    isCaseIErasure_iff_exists_image_union.mp (Finset.mem_filter.mp hE).2
  rw [Finset.mem_image]
  refine ⟨({c₁, c₂}, G), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_pair hc12⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hG⟩⟩,
    by simp [caseIParamMap, Finset.biUnion_insert]⟩

/-- There are at most `Nat.choose (m + 1) 2 * Nat.choose n (r + 1)` Case I erasure patterns in
`Fin n × Fin (m + 1)`. -/
theorem card_caseIErasure_le (n m r : ℕ) [NeZero n] [DecidablePred (IsCaseIErasure n m r)] :
    ((Finset.univ : Finset (Finset (Fin n × Fin (m + 1)))).filter (IsCaseIErasure n m r)).card ≤
      Nat.choose (m + 1) 2 * Nat.choose n (r + 1) := by
  calc ((Finset.univ : Finset (Finset (Fin n × Fin (m + 1)))).filter (IsCaseIErasure n m r)).card
    _ ≤ ((((Finset.univ : Finset (Fin (m + 1))).powersetCard 2) ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard (r + 1))).image
          (caseIParamMap n m)).card :=
        Finset.card_le_card (caseIErasure_subset_image n m r)
    _ ≤ (((Finset.univ : Finset (Fin (m + 1))).powersetCard 2) ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard (r + 1))).card :=
        Finset.card_image_le
    _ = Nat.choose (m + 1) 2 * Nat.choose n (r + 1) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Upper bound on the number of uncorrectable `(2r + 2)`-symbol erasure patterns in an
`(n, k, m, a = 1)`-GSRC (`r = n - k`). -/
theorem corollary3_uncorrectable_card_le {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ}
    [NeZero n] {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) (α : F)
    [DecidablePred fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))] :
    let r := n - k
    let total := (Finset.univ : Finset (Fin n × Fin (m + 1))).powersetCard (2 * r + 2)
    let correctable := total.filter fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))
    (total \ correctable).card ≤ Nat.choose (m + 1) 2 * Nat.choose n (r + 1) := by
  classical
  intro r total correctable
  have hsub : total \ correctable ⊆
      (Finset.univ : Finset (Finset (Fin n × Fin (m + 1)))).filter (IsCaseIErasure n m r) := by
    intro E hE
    rcases Finset.mem_sdiff.mp hE with ⟨hEtot, hEncorr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ E, Classical.byContradiction fun hnot ↦
      hEncorr (Finset.mem_filter.mpr ⟨hEtot, theorem2_not_caseI_finset hmds hfin α E
        (Finset.mem_powersetCard.mp hEtot).2 hnot⟩)⟩
  exact (Finset.card_le_card hsub).trans (card_caseIErasure_le n m r)

/-- **Corollary 3 (`\label{col3}`, Eq. (4), rational form)**: In an `(n, k, m, a = 1)`-GSRC over
any field `F` with `(n, k)` MDS column code `C_col` (`1 ≤ m`, `1 ≤ k`, `k < n`, `m + 1 ≤ n`,
`r = n - k`), the fraction of `(2r + 2)`-symbol erasure patterns that are correctable is at least
`1 - C(m + 1, 2) * C(n, r + 1) / C((m + 1) * n, 2 * r + 2)`. -/
theorem corollary3_recovery_prob_rat {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ}
    [NeZero n] (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) (_hmn : m + 1 ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F)
    [DecidablePred fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))] :
    let r := n - k
    let total := (Finset.univ : Finset (Fin n × Fin (m + 1))).powersetCard (2 * r + 2)
    let correctable := total.filter fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))
    (correctable.card : ℚ) / (total.card : ℚ) ≥
      1 - ((Nat.choose (m + 1) 2 * Nat.choose n (r + 1) : ℚ) /
        (Nat.choose ((m + 1) * n) (2 * r + 2) : ℚ)) := by
  intro r total correctable
  have htot_card : total.card = Nat.choose ((m + 1) * n) (2 * r + 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  have hle_mn : 2 * r + 2 ≤ (m + 1) * n := by
    have h2n : 2 * r + 2 ≤ 2 * n := by omega
    have h2m : 2 * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have htot_pos : (0 : ℚ) < (total.card : ℚ) := by
    rw [htot_card, Nat.cast_pos]
    exact Nat.choose_pos hle_mn
  have hsum : correctable.card + (total \ correctable).card = total.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have huncorr : ((total \ correctable).card : ℚ) ≤
      (Nat.choose (m + 1) 2 * Nat.choose n (r + 1) : ℚ) := by
    exact_mod_cast corollary3_uncorrectable_card_le (m := m) hmds hfin α
  have hsum_q : (correctable.card : ℚ) + ((total \ correctable).card : ℚ) = (total.card : ℚ) := by
    exact_mod_cast hsum
  rw [ge_iff_le, htot_card] at *
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ htot_pos]
  linarith

/-- **Corollary 3 (`\label{col3}`, Eq. (4), real form)**: Real-valued version of
`corollary3_recovery_prob_rat`. -/
theorem corollary3_recovery_prob {F : Type*} [Field F] [DecidableEq F] {n k m : ℕ}
    [NeZero n] (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) (hmn : m + 1 ≤ n)
    {C_col : LinearCode F (Fin n)} (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = k)
    (α : F)
    [DecidablePred fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))] :
    let r := n - k
    let total := (Finset.univ : Finset (Fin n × Fin (m + 1))).powersetCard (2 * r + 2)
    let correctable := total.filter fun (E : Finset (Fin n × Fin (m + 1))) ↦
      LinearCode.IsCorrectableErasure (gsrcLinearCode (m := m) (a := 1) C_col α)
        (E : Set (Fin n × Fin (m + 1)))
    (correctable.card : ℝ) / (total.card : ℝ) ≥
      1 - ((Nat.choose (m + 1) 2 * Nat.choose n (r + 1) : ℝ) /
        (Nat.choose ((m + 1) * n) (2 * r + 2) : ℝ)) := by
  simpa using Rat.cast_le (K := ℝ).mpr (corollary3_recovery_prob_rat hm hk hkn hmn hmds hfin α)

end Corollary3

end Papers.arxiv_2309_01963

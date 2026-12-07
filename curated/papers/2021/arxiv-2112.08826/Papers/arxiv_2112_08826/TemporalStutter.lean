module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh-Hai Tran, Igor Konnov, Josef Widder,
   "A case study on parametric verification of failure detectors", arXiv:2112.08826,
   https://arxiv.org/abs/2112.08826, DOI: https://doi.org/10.46298/lmcs-19(1:17)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Order.Monotone.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

/-!
# Stuttering Equivalence, Next-Free LTL, and Quantifier Movement

This module formalizes stuttering equivalence on infinite traces, functoriality and stuttering
invariance of next-free Linear Temporal Logic (`LTL\X`), and indexed finite-conjunction
quantifier-movement lemmas used in cutoff proofs for symmetric distributed algorithms
(`arXiv:2112.08826v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Stuttering partitions and equivalence**: `StutterPartition`, `StutterEquiv`,
  `stutterEquiv_iff_block_eq`, equivalence relation (`StutterEquiv.refl`, `StutterEquiv.symm`,
  `StutterEquiv.trans`, `stutterEquiv_setoid`), trace/suffix structural lemmas
  (`StutterEquiv.head_eq`, `StutterEquiv.map`, `StutterEquiv.suffix_matched`,
  `StutterEquiv.suffix_matched_of_mem`, `stutterEquiv_drop_const_block`, `stutterEquiv_drop_dup`,
  `stutterEquiv_insert_dup`, `stutterEquiv_of_const_tail_split`), and trace-lifting results
  (`StutterEquiv.lift_of_same_adj_eq`, `StutterEquiv.lift_of_same_adj_eq_tail_split`).
- **Next-free LTL (`LTL\X`)**: `mapFormula`, `satisfies_mapFormula`, `IsNextFree`,
  `IsNextFree.satisfies_congr_of_stutterEquiv`,
  `IsNextFree.satisfies_congr_of_stutterEquiv_trace`, and `exists_not_stutterInvariant_next`.
- **Indexed finite conjunctions and quantifier movement**: `finAllConj`, `finNeqConj`,
  `finPairConj`, `forall_satisfies_finAllConj_iff`, `forall_satisfies_finNeqConj_iff`,
  `isNextFree_eventually_always_finPairConj`, `isNextFree_finPairConj_eventually_always`,
  `satisfies_eventually_always_finPairConj_iff`, and `satisfies_always_finPairConj_iff`.

## Source correspondence

- `ltl.tex`:
  - Lines 42–57: `StutterPartition`, `StutterEquiv`, `stutterEquiv_iff_block_eq`.
  - Lines 60–62: `IsNextFree`, `IsNextFree.satisfies_congr_of_stutterEquiv`.
- `netys20/netys20-appendix.tex`:
  - `\label{prop:MoveQuantifiersOne}`: `forall_satisfies_finAllConj_iff`.
  - `\label{prop:MoveQuantifiersTwo}`: `forall_satisfies_finNeqConj_iff`.
  - `\label{prop:MoveQuantifiers}`: `isNextFree_eventually_always_finPairConj`,
    `isNextFree_finPairConj_eventually_always`, `satisfies_eventually_always_finPairConj_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### Stuttering partitions -/

section StutterPartition

/-- A stuttering block partition of `ℕ`: a strictly increasing sequence starting at `0`. -/
def StutterPartition (idx : ℕ → ℕ) : Prop :=
  idx 0 = 0 ∧ StrictMono idx

/-- Definitional unfolding of `StutterPartition`. -/
lemma stutterPartition_def (idx : ℕ → ℕ) :
    StutterPartition idx = (idx 0 = 0 ∧ StrictMono idx) := rfl

/-- Characterization of `StutterPartition`. -/
lemma stutterPartition_iff (idx : ℕ → ℕ) :
    StutterPartition idx ↔ idx 0 = 0 ∧ StrictMono idx := Iff.rfl

/-- Every stuttering partition begins at `0`. -/
theorem StutterPartition.zero_eq {idx : ℕ → ℕ} (h : StutterPartition idx) : idx 0 = 0 := h.1

/-- Every stuttering partition is strictly monotone. -/
theorem StutterPartition.strictMono {idx : ℕ → ℕ} (h : StutterPartition idx) : StrictMono idx := h.2

/-- Every stuttering partition is monotone. -/
theorem StutterPartition.mono {idx : ℕ → ℕ} (h : StutterPartition idx) : Monotone idx :=
  h.2.monotone

/-- Consecutive boundaries of a stuttering partition strictly increase. -/
theorem StutterPartition.lt_succ {idx : ℕ → ℕ} (h : StutterPartition idx) (l : ℕ) :
    idx l < idx (l + 1) :=
  h.2 (Nat.lt_succ_self l)

/-- Every block boundary satisfies `l ≤ idx l`. -/
theorem StutterPartition.id_le {idx : ℕ → ℕ} (h : StutterPartition idx) (l : ℕ) : l ≤ idx l := by
  induction l with
  | zero => simp [h.zero_eq]
  | succ l ih =>
    have hlt := h.lt_succ l
    omega

/-- Every index `n : ℕ` lies inside a half-open block `[idx l, idx (l + 1))`. -/
theorem StutterPartition.exists_block {idx : ℕ → ℕ} (h : StutterPartition idx) (n : ℕ) :
    ∃ l : ℕ, idx l ≤ n ∧ n < idx (l + 1) := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp [h.zero_eq]
    · simpa [h.zero_eq] using h.lt_succ 0
  | succ n ih =>
    obtain ⟨l, hle, hlt⟩ := ih
    by_cases hnext : n + 1 < idx (l + 1)
    · exact ⟨l, Nat.le_succ_of_le hle, hnext⟩
    · have heq : n + 1 = idx (l + 1) := by omega
      exact ⟨l + 1, heq.symm.le, heq ▸ h.lt_succ (l + 1)⟩

/-- Block membership `[idx l, idx (l + 1))` uniquely determines the block index `l`. -/
theorem StutterPartition.block_unique {idx : ℕ → ℕ} (h : StutterPartition idx)
    {l₁ l₂ n : ℕ} (h₁ : idx l₁ ≤ n) (h₁' : n < idx (l₁ + 1))
    (h₂ : idx l₂ ≤ n) (h₂' : n < idx (l₂ + 1)) : l₁ = l₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : idx (l₁ + 1) ≤ idx l₂ := h.mono (Nat.succ_le_of_lt hlt)
    omega
  · have hle : idx (l₂ + 1) ≤ idx l₁ := h.mono (Nat.succ_le_of_lt hgt)
    omega

/-- The unique block index containing `n` in a stuttering partition `idx`. -/
noncomputable def blockOf (idx : ℕ → ℕ) (h : StutterPartition idx) (n : ℕ) : ℕ :=
  Classical.choose (h.exists_block n)

lemma blockOf_mem {idx : ℕ → ℕ} (h : StutterPartition idx) (n : ℕ) :
    idx (blockOf idx h n) ≤ n ∧ n < idx (blockOf idx h n + 1) :=
  Classical.choose_spec (h.exists_block n)

lemma blockOf_eq_of_mem {idx : ℕ → ℕ} (h : StutterPartition idx) {l n : ℕ}
    (hle : idx l ≤ n) (hlt : n < idx (l + 1)) : blockOf idx h n = l :=
  h.block_unique (blockOf_mem h n).1 (blockOf_mem h n).2 hle hlt

private lemma stutterPartition_piecewise_linear {f : ℕ → ℕ} {K c : ℕ}
    (hf0 : f 0 = 0) (hf_lt : ∀ l, l + 1 ≤ K → f l < f (l + 1)) (hc : f K < c) :
    StutterPartition (fun l ↦ if l ≤ K then f l else c + (l - (K + 1))) := by
  refine ⟨by simp [hf0], strictMono_nat_of_lt_succ fun l ↦ ?_⟩
  by_cases hl1 : l + 1 ≤ K
  · have hl : l ≤ K := Nat.le_of_succ_le hl1
    simp only [hl, ↓reduceIte, hl1]
    exact hf_lt l hl1
  · by_cases hl : l ≤ K
    · have heq : l = K := by omega
      subst heq
      simp only [le_rfl, ↓reduceIte, hl1]
      omega
    · simp only [hl, ↓reduceIte, hl1]
      omega

end StutterPartition

/-! ### Stuttering equivalence on infinite traces -/

section StutterEquiv

/-- Two infinite traces `w, w' : ℕ → α` are stuttering equivalent if there exist strictly
increasing partitions `idx, idx'` starting at `0` such that on every block `l`, all entries of `w`
in `[idx l, idx (l + 1))` equal all entries of `w'` in `[idx' l, idx' (l + 1))`. -/
def StutterEquiv {α : Type*} (w w' : ℕ → α) : Prop :=
  ∃ idx idx' : ℕ → ℕ, idx 0 = 0 ∧ StrictMono idx ∧ idx' 0 = 0 ∧ StrictMono idx' ∧
    ∀ l : ℕ, ∀ m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m'

/-- Definitional unfolding of `StutterEquiv`. -/
lemma stutterEquiv_def {α : Type*} (w w' : ℕ → α) :
    StutterEquiv w w' =
      (∃ idx idx' : ℕ → ℕ, idx 0 = 0 ∧ StrictMono idx ∧ idx' 0 = 0 ∧ StrictMono idx' ∧
        ∀ l : ℕ, ∀ m, idx l ≤ m → m < idx (l + 1) →
          ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m') := rfl

/-- Characterization of `StutterEquiv` in terms of `StutterPartition`. -/
theorem stutterEquiv_iff_partition {α : Type*} (w w' : ℕ → α) :
    StutterEquiv w w' ↔
      ∃ idx idx' : ℕ → ℕ, StutterPartition idx ∧ StutterPartition idx' ∧
        ∀ l : ℕ, ∀ m, idx l ≤ m → m < idx (l + 1) →
          ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m' := by
  constructor
  · rintro ⟨idx, idx', h0, hm, h0', hm', hb⟩
    exact ⟨idx, idx', ⟨h0, hm⟩, ⟨h0', hm'⟩, hb⟩
  · rintro ⟨idx, idx', ⟨h0, hm⟩, ⟨h0', hm'⟩, hb⟩
    exact ⟨idx, idx', h0, hm, h0', hm', hb⟩

/-- Equivalence between `StutterEquiv` and the blockwise endpoint-equality formulation
`w (idx l) = ... = w (idx (l + 1) - 1) = w' (idx' l) = ... = w' (idx' (l + 1) - 1)`. -/
theorem stutterEquiv_iff_block_eq {α : Type*} (w w' : ℕ → α) :
    StutterEquiv w w' ↔
      ∃ idx idx' : ℕ → ℕ, StutterPartition idx ∧ StutterPartition idx' ∧
        ∀ l : ℕ, w (idx l) = w' (idx' l) ∧
          (∀ m, idx l ≤ m → m ≤ idx (l + 1) - 1 → w m = w (idx l)) ∧
          (∀ m', idx' l ≤ m' → m' ≤ idx' (l + 1) - 1 → w' m' = w' (idx' l)) := by
  rw [stutterEquiv_iff_partition]
  constructor
  · rintro ⟨idx, idx', hidx, hidx', hb⟩
    refine ⟨idx, idx', hidx, hidx', fun l ↦ ?_⟩
    have hlt := hidx.lt_succ l
    have hlt' := hidx'.lt_succ l
    refine ⟨hb l (idx l) le_rfl hlt (idx' l) le_rfl hlt', ?_, ?_⟩
    · intro m hm hm1
      have h1 := hb l m hm (by omega) (idx' l) le_rfl hlt'
      have h2 := hb l (idx l) le_rfl hlt (idx' l) le_rfl hlt'
      exact h1.trans h2.symm
    · intro m' hm' hm1'
      have h1 := hb l (idx l) le_rfl hlt m' hm' (by omega)
      have h2 := hb l (idx l) le_rfl hlt (idx' l) le_rfl hlt'
      exact h1.symm.trans h2
  · rintro ⟨idx, idx', hidx, hidx', hb⟩
    refine ⟨idx, idx', hidx, hidx', fun l m hm hlt m' hm' hlt' ↦ ?_⟩
    obtain ⟨heq, hw, hw'⟩ := hb l
    exact (hw m hm (Nat.le_pred_of_lt hlt)).trans
      (heq.trans (hw' m' hm' (Nat.le_pred_of_lt hlt')).symm)

/-- Stuttering equivalence is reflexive. -/
theorem StutterEquiv.refl {α : Type*} (w : ℕ → α) : StutterEquiv w w := by
  refine ⟨id, id, rfl, strictMono_id, rfl, strictMono_id, fun l m hm hlt m' hm' hlt' ↦ ?_⟩
  dsimp at hm hlt hm' hlt'
  have hm_eq : m = l := by omega
  have hm'_eq : m' = l := by omega
  rw [hm_eq, hm'_eq]

/-- Stuttering equivalence is symmetric. -/
theorem StutterEquiv.symm {α : Type*} {w w' : ℕ → α} (h : StutterEquiv w w') :
    StutterEquiv w' w := by
  obtain ⟨idx, idx', h0, hm, h0', hm', hb⟩ := h
  exact ⟨idx', idx, h0', hm', h0, hm,
    fun l m' hm' hlt' m hm hlt ↦ (hb l m hm hlt m' hm' hlt').symm⟩

/-! #### Canonical jump compression for transitivity -/

private noncomputable def canonIdx {α : Type*} (v : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | l + 1 =>
    @dite _ (∃ n > canonIdx v l, v n ≠ v (canonIdx v l)) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ canonIdx v l + 1)

private lemma canonIdx_zero {α : Type*} (v : ℕ → α) : canonIdx v 0 = 0 := rfl

private lemma canonIdx_lt_succ {α : Type*} (v : ℕ → α) (l : ℕ) :
    canonIdx v l < canonIdx v (l + 1) := by
  classical
  dsimp [canonIdx]
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · exact Nat.lt_succ_self _

private lemma canonIdx_partition {α : Type*} (v : ℕ → α) : StutterPartition (canonIdx v) :=
  ⟨canonIdx_zero v, strictMono_nat_of_lt_succ (canonIdx_lt_succ v)⟩

private lemma canonIdx_const_block {α : Type*} (v : ℕ → α) (l m : ℕ)
    (hle : canonIdx v l ≤ m) (hlt : m < canonIdx v (l + 1)) : v m = v (canonIdx v l) := by
  classical
  rcases eq_or_lt_of_le hle with rfl | hm_gt
  · rfl
  · dsimp [canonIdx] at hlt
    split_ifs at hlt with h
    · by_contra hne
      exact @Nat.find_min _ (Classical.decPred _) h m hlt ⟨hm_gt, hne⟩
    · omega

private def IsJump {α : Type*} (v : ℕ → α) (n : ℕ) : Prop :=
  n = 0 ∨ (0 < n ∧ v n ≠ v (n - 1))

private lemma isJump_canonIdx_succ {α : Type*} (v : ℕ → α) (l : ℕ)
    (h : ∃ n > canonIdx v l, v n ≠ v (canonIdx v l)) :
    IsJump v (canonIdx v (l + 1)) := by
  classical
  have hdef : canonIdx v (l + 1) = @Nat.find _ (Classical.decPred _) h := by
    dsimp [canonIdx]
    split_ifs with h'
    · rfl
    · exact absurd h h'
  have hspec := @Nat.find_spec _ (Classical.decPred _) h
  have hgt : canonIdx v l < @Nat.find _ (Classical.decPred _) h := hspec.1
  have hpred_eq := canonIdx_const_block v l (@Nat.find _ (Classical.decPred _) h - 1)
    (Nat.le_pred_of_lt hgt) (by rw [hdef]; omega)
  right
  refine ⟨by omega, ?_⟩
  rw [hdef, hpred_eq]
  exact hspec.2

private lemma exists_partition_eq_of_isJump {α : Type*} {u v : ℕ → α} {a b : ℕ → ℕ}
    (ha : StutterPartition a) (hb : StutterPartition b)
    (hab : ∀ i m, a i ≤ m → m < a (i + 1) → ∀ m', b i ≤ m' → m' < b (i + 1) → u m = v m')
    {n : ℕ} (hn : IsJump v n) : ∃ i, b i = n := by
  rcases hn with rfl | ⟨hpos, hne⟩
  · exact ⟨0, hb.zero_eq⟩
  · obtain ⟨i, hle, hlt⟩ := hb.exists_block n
    refine ⟨i, le_antisymm hle ?_⟩
    by_contra hlt_bi
    have hlt_bi' : b i < n := Nat.lt_of_not_ge hlt_bi
    have h1 := hab i (a i) le_rfl (ha.lt_succ i) n hle hlt
    have h2 := hab i (a i) le_rfl (ha.lt_succ i) (n - 1) (Nat.le_pred_of_lt hlt_bi') (by omega)
    exact hne (h1.symm.trans h2)

private lemma canonIdx_tail_const {α : Type*} (v : ℕ → α) {L : ℕ}
    (hL : ¬ ∃ n > canonIdx v L, v n ≠ v (canonIdx v L)) :
    ∀ n ≥ canonIdx v L, v n = v (canonIdx v L) := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rfl
  · by_contra hne
    exact hL ⟨n, hgt, hne⟩

private noncomputable def canonTrace {α : Type*} (v : ℕ → α) : ℕ → α :=
  fun l ↦ v (canonIdx v l)

private lemma exists_partition_to_canonTrace {α : Type*} {u v : ℕ → α} (huv : StutterEquiv u v) :
    ∃ idx : ℕ → ℕ, StutterPartition idx ∧
      ∀ l m, idx l ≤ m → m < idx (l + 1) → u m = canonTrace v l := by
  classical
  rw [stutterEquiv_iff_partition] at huv
  obtain ⟨a, b, ha, hb, hab⟩ := huv
  have hcv := canonIdx_partition v
  by_cases hinf : ∀ l : ℕ, ∃ n > canonIdx v l, v n ≠ v (canonIdx v l)
  · have hjump : ∀ l : ℕ, ∃ i : ℕ, b i = canonIdx v l := fun l ↦ by
      cases l with
      | zero => exact ⟨0, by rw [hb.zero_eq, canonIdx_zero]⟩
      | succ l => exact exists_partition_eq_of_isJump ha hb hab (isJump_canonIdx_succ v l (hinf l))
    let iFn : ℕ → ℕ := fun l ↦ Classical.choose (hjump l)
    have hiFn : ∀ l, b (iFn l) = canonIdx v l := fun l ↦ Classical.choose_spec (hjump l)
    have hi0 : iFn 0 = 0 := hb.strictMono.injective (by rw [hiFn 0, canonIdx_zero, hb.zero_eq])
    have hi_mono : StrictMono iFn := fun l₁ l₂ hl ↦ by
      rw [← hb.strictMono.lt_iff_lt, hiFn l₁, hiFn l₂]
      exact hcv.strictMono hl
    refine ⟨fun l ↦ a (iFn l), ⟨by simp [hi0, ha.zero_eq], ha.strictMono.comp hi_mono⟩,
      fun l m hm hlt ↦ ?_⟩
    obtain ⟨i, hmi, hmi'⟩ := ha.exists_block m
    have hi_lo : iFn l ≤ i := by
      have : iFn l < i + 1 := ha.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hm hmi')
      omega
    have hi_hi : i < iFn (l + 1) := ha.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hmi hlt)
    have hb_lo : canonIdx v l ≤ b i := by rw [← hiFn l]; exact hb.mono hi_lo
    have hb_hi : b i < canonIdx v (l + 1) := by rw [← hiFn (l + 1)]; exact hb.strictMono hi_hi
    exact (hab i m hmi hmi' (b i) le_rfl (hb.lt_succ i)).trans
      (canonIdx_const_block v l (b i) hb_lo hb_hi)
  · have hex : ∃ l : ℕ, ¬ ∃ n > canonIdx v l, v n ≠ v (canonIdx v l) := not_forall.mp hinf
    let L := Nat.find hex
    have hL : ¬ ∃ n > canonIdx v L, v n ≠ v (canonIdx v L) := Nat.find_spec hex
    have hjump : ∀ l, l ≤ L → ∃ i : ℕ, b i = canonIdx v l := fun l hl ↦ by
      cases l with
      | zero => exact ⟨0, by rw [hb.zero_eq, canonIdx_zero]⟩
      | succ k =>
        have hk : k < L := Nat.lt_of_succ_le hl
        have hk_spec : ∃ n > canonIdx v k, v n ≠ v (canonIdx v k) :=
          by_contra fun hnot ↦ Nat.find_min hex hk hnot
        exact exists_partition_eq_of_isJump ha hb hab (isJump_canonIdx_succ v k hk_spec)
    let iFn : ℕ → ℕ := fun l ↦ if hl : l ≤ L then Classical.choose (hjump l hl) else 0
    have hiFn : ∀ l, l ≤ L → b (iFn l) = canonIdx v l := fun l hl ↦ by
      simp only [iFn, hl, ↓reduceDIte]
      exact Classical.choose_spec (hjump l hl)
    have hi0 : iFn 0 = 0 :=
      hb.strictMono.injective (by rw [hiFn 0 (Nat.zero_le L), canonIdx_zero, hb.zero_eq])
    let idx : ℕ → ℕ := fun l ↦ if l ≤ L then a (iFn l) else (a (iFn L) + 1) + (l - (L + 1))
    have hidx : StutterPartition idx := by
      refine stutterPartition_piecewise_linear (by simp [hi0, ha.zero_eq]) (fun l hl1 ↦ ?_)
        (Nat.lt_succ_self _)
      have hl : l ≤ L := Nat.le_of_succ_le hl1
      have hb_lt : b (iFn l) < b (iFn (l + 1)) := by
        rw [hiFn l hl, hiFn (l + 1) hl1]
        exact hcv.lt_succ l
      exact ha.strictMono (hb.strictMono.lt_iff_lt.mp hb_lt)
    refine ⟨idx, hidx, fun l m hm hlt ↦ ?_⟩
    obtain ⟨i, hmi, hmi'⟩ := ha.exists_block m
    have huv_eq : u m = v (b i) := hab i m hmi hmi' (b i) le_rfl (hb.lt_succ i)
    by_cases hl : l < L
    · have hl0 : l ≤ L := Nat.le_of_lt hl
      have hl1 : l + 1 ≤ L := Nat.succ_le_of_lt hl
      have hm' : a (iFn l) ≤ m := by simpa [idx, hl0] using hm
      have hlt' : m < a (iFn (l + 1)) := by simpa [idx, hl1] using hlt
      have hi_lo : iFn l ≤ i := by
        have : iFn l < i + 1 := ha.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hm' hmi')
        omega
      have hi_hi : i < iFn (l + 1) := ha.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hmi hlt')
      have hb_lo : canonIdx v l ≤ b i := by rw [← hiFn l hl0]; exact hb.mono hi_lo
      have hb_hi : b i < canonIdx v (l + 1) := by rw [← hiFn (l + 1) hl1]; exact hb.strictMono hi_hi
      exact huv_eq.trans (canonIdx_const_block v l (b i) hb_lo hb_hi)
    · have hl_ge : L ≤ l := Nat.le_of_not_lt hl
      have hidxL : idx L = a (iFn L) := by simp [idx]
      have hm_ge : a (iFn L) ≤ m := hidxL ▸ le_trans (hidx.mono hl_ge) hm
      have hi_ge : iFn L ≤ i := by
        have : iFn L < i + 1 := ha.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hm_ge hmi')
        omega
      have hb_ge : canonIdx v L ≤ b i := by rw [← hiFn L le_rfl]; exact hb.mono hi_ge
      have h1 : v (b i) = v (canonIdx v L) := canonIdx_tail_const v hL (b i) hb_ge
      have h2 : v (canonIdx v l) = v (canonIdx v L) :=
        canonIdx_tail_const v hL (canonIdx v l) (hcv.mono hl_ge)
      exact huv_eq.trans (h1.trans h2.symm)

/-- Stuttering equivalence is transitive. -/
theorem StutterEquiv.trans {α : Type*} {u v w : ℕ → α}
    (huv : StutterEquiv u v) (hvw : StutterEquiv v w) : StutterEquiv u w := by
  obtain ⟨idx_u, hidx_u, hu⟩ := exists_partition_to_canonTrace huv
  obtain ⟨idx_w, hidx_w, hw⟩ := exists_partition_to_canonTrace hvw.symm
  rw [stutterEquiv_iff_partition]
  refine ⟨idx_u, idx_w, hidx_u, hidx_w, fun l m hm hlt m' hm' hlt' ↦ ?_⟩
  exact (hu l m hm hlt).trans (hw l m' hm' hlt').symm

/-- `StutterEquiv` is an equivalence relation on `ℕ → α`. -/
theorem stutterEquiv_equivalence (α : Type*) : Equivalence (@StutterEquiv α) where
  refl := StutterEquiv.refl
  symm := StutterEquiv.symm
  trans := StutterEquiv.trans

/-- Setoid induced by `StutterEquiv` on infinite traces `ℕ → α`. -/
def stutterEquiv_setoid (α : Type*) : Setoid (ℕ → α) where
  r := StutterEquiv
  iseqv := stutterEquiv_equivalence α

/-! #### Structural and suffix lemmas for stuttering equivalence -/

/-- Stuttering-equivalent traces agree at index `0`. -/
theorem StutterEquiv.head_eq {α : Type*} {w w' : ℕ → α} (h : StutterEquiv w w') : w 0 = w' 0 := by
  rw [stutterEquiv_iff_partition] at h
  obtain ⟨idx, idx', hidx, hidx', hb⟩ := h
  exact hb 0 0 (by simp [hidx.zero_eq]) (by simpa [hidx.zero_eq] using hidx.lt_succ 0)
    0 (by simp [hidx'.zero_eq]) (by simpa [hidx'.zero_eq] using hidx'.lt_succ 0)

/-- Post-composition preserves stuttering equivalence. -/
theorem StutterEquiv.map {α β : Type*} (f : α → β) {w w' : ℕ → α} (h : StutterEquiv w w') :
    StutterEquiv (f ∘ w) (f ∘ w') := by
  obtain ⟨idx, idx', h0, hm, h0', hm', hb⟩ := h
  exact ⟨idx, idx', h0, hm, h0', hm',
    fun l m hm1 hlt1 m' hm2 hlt2 ↦ congrArg f (hb l m hm1 hlt1 m' hm2 hlt2)⟩

private lemma shifted_partition_of_mem {idx : ℕ → ℕ} (hidx : StutterPartition idx)
    {l m : ℕ} (hlt : m < idx (l + 1)) :
    StutterPartition (fun k ↦ match k with | 0 => 0 | k + 1 => idx (l + k + 1) - m) := by
  refine ⟨rfl, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
  cases k with
  | zero =>
    change 0 < idx (l + 0 + 1) - m
    rw [Nat.add_zero]
    omega
  | succ k =>
    change idx (l + k + 1) - m < idx (l + (k + 1) + 1) - m
    have hlt_s := hidx.lt_succ (l + k + 1)
    have hge : m < idx (l + k + 1) := lt_of_lt_of_le hlt (hidx.mono (by omega))
    have heq : l + (k + 1) + 1 = l + k + 1 + 1 := by omega
    rw [heq]
    omega

private lemma shifted_mem {idx : ℕ → ℕ} (hidx : StutterPartition idx)
    {l m k a : ℕ} (hm : idx l ≤ m) (hlt : m < idx (l + 1))
    (ha1 : (match k with | 0 => 0 | k + 1 => idx (l + k + 1) - m) ≤ a)
    (ha2 : a < idx (l + k + 1) - m) :
    idx (l + k) ≤ a + m ∧ a + m < idx (l + k + 1) := by
  cases k with
  | zero =>
    rw [Nat.add_zero] at ha2 ⊢
    exact ⟨le_trans hm (Nat.le_add_left m a), by omega⟩
  | succ k =>
    have hge : m < idx (l + k + 1) := lt_of_lt_of_le hlt (hidx.mono (by omega))
    have heq1 : l + (k + 1) = l + k + 1 := by omega
    rw [heq1] at ha2 ⊢
    change idx (l + k + 1) - m ≤ a at ha1
    omega

/-- Suffixes starting inside corresponding blocks `[idx l, idx (l + 1))` and
`[idx' l, idx' (l + 1))` remain stuttering equivalent. -/
theorem StutterEquiv.suffix_matched_mem_both {α : Type*} {w w' : ℕ → α}
    {idx idx' : ℕ → ℕ} (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m')
    {l m m' : ℕ} (hm : idx l ≤ m) (hlt : m < idx (l + 1))
    (hm' : idx' l ≤ m') (hlt' : m' < idx' (l + 1)) :
    StutterEquiv (LTL.suffix w m) (LTL.suffix w' m') := by
  let sidx : ℕ → ℕ | 0 => 0 | k + 1 => idx (l + k + 1) - m
  let sidx' : ℕ → ℕ | 0 => 0 | k + 1 => idx' (l + k + 1) - m'
  have hsidx := shifted_partition_of_mem hidx hlt
  have hsidx' := shifted_partition_of_mem hidx' hlt'
  rw [stutterEquiv_iff_partition]
  refine ⟨sidx, sidx', hsidx, hsidx', fun k a ha ha' b hb_le hb_lt ↦ ?_⟩
  have hma := shifted_mem hidx hm hlt ha ha'
  have hmb := shifted_mem hidx' hm' hlt' hb_le hb_lt
  exact hb (l + k) (a + m) hma.1 hma.2 (b + m') hmb.1 hmb.2

/-- Suffixes starting at matching partition boundaries `idx l` and `idx' l` are stuttering
equivalent. -/
theorem StutterEquiv.suffix_matched {α : Type*} {w w' : ℕ → α}
    {idx idx' : ℕ → ℕ} (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m')
    (l : ℕ) : StutterEquiv (LTL.suffix w (idx l)) (LTL.suffix w' (idx' l)) :=
  StutterEquiv.suffix_matched_mem_both hidx hidx' hb le_rfl (hidx.lt_succ l) le_rfl
    (hidx'.lt_succ l)

/-- Suffixes starting at `m ∈ [idx l, idx (l + 1))` and `idx' l` are stuttering equivalent. -/
theorem StutterEquiv.suffix_matched_of_mem {α : Type*} {w w' : ℕ → α}
    {idx idx' : ℕ → ℕ} (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m')
    {l m : ℕ} (hm : idx l ≤ m) (hlt : m < idx (l + 1)) :
    StutterEquiv (LTL.suffix w m) (LTL.suffix w' (idx' l)) :=
  StutterEquiv.suffix_matched_mem_both hidx hidx' hb hm hlt le_rfl (hidx'.lt_succ l)

/-- Suffixes starting at `idx l` and `m' ∈ [idx' l, idx' (l + 1))` are stuttering equivalent. -/
theorem StutterEquiv.suffix_matched_of_mem_right {α : Type*} {w w' : ℕ → α}
    {idx idx' : ℕ → ℕ} (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → w m = w' m')
    {l m' : ℕ} (hm' : idx' l ≤ m') (hlt' : m' < idx' (l + 1)) :
    StutterEquiv (LTL.suffix w (idx l)) (LTL.suffix w' m') :=
  StutterEquiv.suffix_matched_mem_both hidx hidx' hb le_rfl (hidx.lt_succ l) hm' hlt'

/-- Dropping a repeated constant block `[a + 1, a + d]` whose values equal `w a` yields a
stuttering-equivalent trace. -/
theorem stutterEquiv_drop_const_block {α : Type*} (w : ℕ → α) (a d : ℕ)
    (hconst : ∀ r, a ≤ r → r ≤ a + d → w r = w a) :
    StutterEquiv w (fun n ↦ if n ≤ a then w n else w (n + d)) := by
  let idx : ℕ → ℕ := fun l ↦ if l ≤ a then l else a + 1 + d + (l - (a + 1))
  have hidx := stutterPartition_piecewise_linear (f := fun l ↦ l) (K := a) (c := a + 1 + d) rfl
    (fun l _ ↦ Nat.lt_succ_self l) (by omega)
  rw [stutterEquiv_iff_partition]
  refine ⟨idx, id, hidx, ⟨rfl, strictMono_id⟩, fun l m hm hlt m' hm' hlt' ↦ ?_⟩
  have hm'_eq : m' = l := by dsimp at hm' hlt'; omega
  rw [hm'_eq]
  rcases Nat.lt_trichotomy l a with hlt_a | rfl | hgt_a
  · have h1 : idx l = l := by dsimp [idx]; split_ifs <;> omega
    have h2 : idx (l + 1) = l + 1 := by dsimp [idx]; split_ifs <;> omega
    have hm_eq : m = l := by omega
    simp [hm_eq, Nat.le_of_lt hlt_a]
  · have h1 : idx l = l := by dsimp [idx]; split_ifs <;> omega
    have h2 : idx (l + 1) = l + 1 + d := by dsimp [idx]; split_ifs <;> omega
    simp [hconst m (by omega) (by omega)]
  · have h1 : idx l = l + d := by dsimp [idx]; split_ifs <;> omega
    have h2 : idx (l + 1) = l + 1 + d := by dsimp [idx]; split_ifs <;> omega
    have hm_eq : m = l + d := by omega
    have hnot : ¬ l ≤ a := by omega
    simp [hm_eq, hnot]

/-- If `w k = w (k + 1)`, dropping index `k + 1` yields a stuttering-equivalent trace. -/
theorem stutterEquiv_drop_dup {α : Type*} (w : ℕ → α) (k : ℕ) (heq : w k = w (k + 1)) :
    StutterEquiv w (fun n ↦ if n ≤ k then w n else w (n + 1)) := by
  apply stutterEquiv_drop_const_block w k 1
  intro r hr1 hr2
  rcases (by omega : r = k ∨ r = k + 1) with rfl | rfl
  · rfl
  · exact heq.symm

/-- Inserting a duplicate of `w k` after position `k` yields a stuttering-equivalent trace. -/
theorem stutterEquiv_insert_dup {α : Type*} (w : ℕ → α) (k : ℕ) :
    StutterEquiv w (fun n ↦ if n ≤ k then w n else w (n - 1)) := by
  let w' : ℕ → α := fun n ↦ if n ≤ k then w n else w (n - 1)
  have heq : w' k = w' (k + 1) := by
    have hnot : ¬ k + 1 ≤ k := by omega
    simp [w', hnot]
  have hdrop := stutterEquiv_drop_dup w' k heq
  have hfun : (fun n ↦ if n ≤ k then w' n else w' (n + 1)) = w := by
    funext n
    by_cases hn : n ≤ k
    · simp [w', hn]
    · have hn1 : ¬ n + 1 ≤ k := by omega
      simp [w', hn, hn1]
  rw [hfun] at hdrop
  exact hdrop.symm

/-- Two traces matching on `[0, k₀)`, equal to `a` on nonempty blocks `[k₀, k₁)` and `[k₀, j₁)`,
and equal to `b` on `[k₁, ∞)` and `[j₁, ∞)` respectively are stuttering equivalent. -/
theorem stutterEquiv_of_const_tail_blocks {α : Type*} {w w' : ℕ → α}
    {k₀ k₁ j₁ : ℕ} (hk : k₀ < k₁) (hj : k₀ < j₁) (a b : α)
    (hpre : ∀ n < k₀, w n = w' n)
    (hw1 : ∀ n, k₀ ≤ n → n < k₁ → w n = a) (hw2 : ∀ n ≥ k₁, w n = b)
    (hw'1 : ∀ n, k₀ ≤ n → n < j₁ → w' n = a) (hw'2 : ∀ n ≥ j₁, w' n = b) :
    StutterEquiv w w' := by
  let idx : ℕ → ℕ := fun l ↦ if l ≤ k₀ then l else k₁ + (l - (k₀ + 1))
  let idx' : ℕ → ℕ := fun l ↦ if l ≤ k₀ then l else j₁ + (l - (k₀ + 1))
  have hidx := stutterPartition_piecewise_linear (f := fun l ↦ l) rfl
    (fun l _ ↦ Nat.lt_succ_self l) hk
  have hidx' := stutterPartition_piecewise_linear (f := fun l ↦ l) rfl
    (fun l _ ↦ Nat.lt_succ_self l) hj
  rw [stutterEquiv_iff_partition]
  refine ⟨idx, idx', hidx, hidx', fun l m hm hlt m' hm' hlt' ↦ ?_⟩
  rcases Nat.lt_trichotomy l k₀ with hl_lt | rfl | hl_gt
  · have h1 : idx l = l := by dsimp [idx]; split_ifs <;> omega
    have h2 : idx (l + 1) = l + 1 := by dsimp [idx]; split_ifs <;> omega
    have h1' : idx' l = l := by dsimp [idx']; split_ifs <;> omega
    have h2' : idx' (l + 1) = l + 1 := by dsimp [idx']; split_ifs <;> omega
    have hm_eq : m = l := by omega
    have hm'_eq : m' = l := by omega
    rw [hm_eq, hm'_eq]
    exact hpre l hl_lt
  · have h1 : idx l = l := by dsimp [idx]; split_ifs <;> omega
    have h2 : idx (l + 1) = k₁ := by dsimp [idx]; split_ifs <;> omega
    have h1' : idx' l = l := by dsimp [idx']; split_ifs <;> omega
    have h2' : idx' (l + 1) = j₁ := by dsimp [idx']; split_ifs <;> omega
    exact (hw1 m (by omega) (by omega)).trans (hw'1 m' (by omega) (by omega)).symm
  · have hnot : ¬ l ≤ k₀ := by omega
    simp only [idx, hnot, ↓reduceIte] at hm
    simp only [idx', hnot, ↓reduceIte] at hm'
    exact (hw2 m (by omega)).trans (hw'2 m' (by omega)).symm

/-- Specialized tail-splitting equivalence where `w` has `w k = a` and `w n = b` for `n ≥ k + 1`,
while `w'` repeats `a` on `[k, j₁)` and takes `b` from `j₁` onwards. -/
theorem stutterEquiv_of_const_tail_split {α : Type*} {w w' : ℕ → α}
    {k j₁ : ℕ} (hj : k < j₁) (a b : α)
    (hpre : ∀ n < k, w n = w' n)
    (hwk : w k = a) (hwtail : ∀ n ≥ k + 1, w n = b)
    (hw'1 : ∀ n, k ≤ n → n < j₁ → w' n = a) (hw'2 : ∀ n ≥ j₁, w' n = b) :
    StutterEquiv w w' := by
  refine stutterEquiv_of_const_tail_blocks (Nat.lt_succ_self k) hj a b hpre ?_ hwtail hw'1 hw'2
  intro n hn1 hn2
  have heq : n = k := by omega
  rw [heq, hwk]

/-! #### Lifting stuttering-equivalent traces along a projection -/

private lemma adj_const_on_interval {β : Type*} {w₂ : ℕ → β} {a b : ℕ}
    (hadj : ∀ t, a ≤ t → t < b → w₂ t = w₂ (t + 1)) :
    ∀ m, a ≤ m → m ≤ b → w₂ m = w₂ a := by
  intro m hle hle'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : w₂ (a + k) = w₂ a := ih (by omega)
    have h2 : w₂ (a + k) = w₂ (a + k + 1) := hadj (a + k) (by omega) (by omega)
    exact h2.symm.trans h1

/-- Lifting a trace `u₁` stuttering-equivalent to `w₁ = P ∘ w₂` when `w₁` adjacency equalities
force `w₂` adjacency equalities, preserving the exact partition `(idx, idx')`. -/
theorem StutterEquiv.lift_of_same_adj_eq_partition {α β : Type*} (P : β → α)
    {u₁ w₁ : ℕ → α} {w₂ : ℕ → β} {idx idx' : ℕ → ℕ}
    (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → u₁ m = w₁ m')
    (hP : ∀ t, P (w₂ t) = w₁ t)
    (hadj : ∀ t, w₁ t = w₁ (t + 1) → w₂ t = w₂ (t + 1)) :
    ∃ u₂ : ℕ → β, (∀ m, P (u₂ m) = u₁ m) ∧
      ∀ l m, idx l ≤ m → m < idx (l + 1) →
        ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → u₂ m = w₂ m' := by
  let u₂ : ℕ → β := fun m ↦ w₂ (idx' (blockOf idx hidx m))
  refine ⟨u₂, fun m ↦ ?_, fun l m hm hlt m' hm' hlt' ↦ ?_⟩
  · have hmem := blockOf_mem hidx m
    let l := blockOf idx hidx m
    change P (w₂ (idx' l)) = u₁ m
    rw [hP]
    exact (hb l m hmem.1 hmem.2 (idx' l) le_rfl (hidx'.lt_succ l)).symm
  · have hbl : blockOf idx hidx m = l := blockOf_eq_of_mem hidx hm hlt
    change w₂ (idx' (blockOf idx hidx m)) = w₂ m'
    rw [hbl]
    have hw2_const : w₂ m' = w₂ (idx' l) := by
      refine adj_const_on_interval (b := idx' (l + 1) - 1) (fun t ht1 ht2 ↦ ?_)
        m' hm' (Nat.le_pred_of_lt hlt')
      apply hadj t
      have h1 := hb l (idx l) le_rfl (hidx.lt_succ l) t ht1 (by omega)
      have h2 := hb l (idx l) le_rfl (hidx.lt_succ l) (t + 1) (by omega) (by omega)
      exact h1.symm.trans h2
    exact hw2_const.symm

/-- Lifting a trace `u₁` stuttering-equivalent to `w₁ = P ∘ w₂` to a trace `u₂`
stuttering-equivalent to `w₂` with `P ∘ u₂ = u₁`, assuming
`w₁ t = w₁ (t + 1) → w₂ t = w₂ (t + 1)`. -/
theorem StutterEquiv.lift_of_same_adj_eq {α β : Type*} (P : β → α)
    {u₁ w₁ : ℕ → α} {w₂ : ℕ → β}
    (hP : ∀ t, P (w₂ t) = w₁ t)
    (hadj : ∀ t, w₁ t = w₁ (t + 1) → w₂ t = w₂ (t + 1))
    (hse : StutterEquiv u₁ w₁) :
    ∃ u₂ : ℕ → β, (∀ m, P (u₂ m) = u₁ m) ∧ StutterEquiv u₂ w₂ := by
  rw [stutterEquiv_iff_partition] at hse
  obtain ⟨idx, idx', hidx, hidx', hb⟩ := hse
  obtain ⟨u₂, hPu, hb₂⟩ := StutterEquiv.lift_of_same_adj_eq_partition P hidx hidx' hb hP hadj
  exact ⟨u₂, hPu, (stutterEquiv_iff_partition u₂ w₂).mpr ⟨idx, idx', hidx, hidx', hb₂⟩⟩

/-- Lifting a trace `u₁` stuttering-equivalent to `w₁ = P ∘ w₂` when `w₁` is constant on
`[idx' L, ∞)` and `w₂` has at most one split at `T ≥ idx' L`. -/
theorem StutterEquiv.lift_of_same_adj_eq_tail_split_at {α β : Type*} (P : β → α)
    {u₁ w₁ : ℕ → α} {w₂ : ℕ → β} {idx idx' : ℕ → ℕ}
    (hidx : StutterPartition idx) (hidx' : StutterPartition idx')
    (hb : ∀ l m, idx l ≤ m → m < idx (l + 1) →
      ∀ m', idx' l ≤ m' → m' < idx' (l + 1) → u₁ m = w₁ m')
    {L T : ℕ} (hLT : idx' L ≤ T)
    (hP : ∀ t, P (w₂ t) = w₁ t)
    (hconst : ∀ t ≥ idx' L, w₁ t = w₁ (idx' L))
    (hadj : ∀ t, t ≠ T → w₁ t = w₁ (t + 1) → w₂ t = w₂ (t + 1)) :
    ∃ u₂ : ℕ → β, (∀ m, P (u₂ m) = u₁ m) ∧ StutterEquiv u₂ w₂ := by
  let newIdx : ℕ → ℕ := fun l ↦ if l ≤ L then idx l else (idx L + 1) + (l - (L + 1))
  let newIdx' : ℕ → ℕ := fun l ↦ if l ≤ L then idx' l else (T + 1) + (l - (L + 1))
  have hnewIdx := stutterPartition_piecewise_linear (K := L) (c := idx L + 1)
    hidx.zero_eq (fun l _ ↦ hidx.lt_succ l) (Nat.lt_succ_self _)
  have hnewIdx' := stutterPartition_piecewise_linear (K := L) (c := T + 1)
    hidx'.zero_eq (fun l _ ↦ hidx'.lt_succ l) (by omega)
  let u₂ : ℕ → β := fun m ↦
    if m < idx L then w₂ (idx' (blockOf idx hidx m))
    else if m = idx L then w₂ (idx' L)
    else w₂ (T + 1)
  refine ⟨u₂, fun m ↦ ?_, ?_⟩
  · by_cases hm : m < idx L
    · have hmem := blockOf_mem hidx m
      let l := blockOf idx hidx m
      simp only [u₂, hm, ↓reduceIte]
      rw [hP]
      exact (hb l m hmem.1 hmem.2 (idx' l) le_rfl (hidx'.lt_succ l)).symm
    · by_cases hmeq : m = idx L
      · subst hmeq
        simp only [u₂, lt_self_iff_false, ↓reduceIte]
        rw [hP]
        exact (hb L (idx L) le_rfl (hidx.lt_succ L) (idx' L) le_rfl (hidx'.lt_succ L)).symm
      · have hm_gt : idx L < m := by omega
        simp only [u₂, hm, ↓reduceIte, hmeq]
        rw [hP, hconst (T + 1) (by omega)]
        let l := blockOf idx hidx m
        have hmem := blockOf_mem hidx m
        have hl_ge : L ≤ l := by
          have : L < l + 1 := hidx.strictMono.lt_iff_lt.mp (lt_of_lt_of_le hm_gt hmem.2.le)
          omega
        have hw1_eq : w₁ (idx' l) = w₁ (idx' L) := hconst (idx' l) (hidx'.mono hl_ge)
        have hu1_eq := hb l m hmem.1 hmem.2 (idx' l) le_rfl (hidx'.lt_succ l)
        exact (hu1_eq.trans hw1_eq).symm
  · rw [stutterEquiv_iff_partition]
    refine ⟨newIdx, newIdx', hnewIdx, hnewIdx', fun l m hm hlt m' hm' hlt' ↦ ?_⟩
    rcases Nat.lt_trichotomy l L with hl_lt | rfl | hl_gt
    · have hl0 : l ≤ L := Nat.le_of_lt hl_lt
      have hl1 : l + 1 ≤ L := Nat.succ_le_of_lt hl_lt
      simp only [newIdx, hl0, ↓reduceIte, hl1] at hm hlt
      simp only [newIdx', hl0, ↓reduceIte, hl1] at hm' hlt'
      have hm_ltL : m < idx L := lt_of_lt_of_le hlt (hidx.mono hl1)
      have hbl : blockOf idx hidx m = l := blockOf_eq_of_mem hidx hm hlt
      simp only [u₂, hm_ltL, ↓reduceIte, hbl]
      have hw2_const : w₂ m' = w₂ (idx' l) := by
        refine adj_const_on_interval (b := idx' (l + 1) - 1) (fun t ht1 ht2 ↦ ?_)
          m' hm' (Nat.le_pred_of_lt hlt')
        have ht_ne : t ≠ T := by have := hidx'.mono hl1; omega
        apply hadj t ht_ne
        have h1 := hb l (idx l) le_rfl (hidx.lt_succ l) t ht1 (by omega)
        have h2 := hb l (idx l) le_rfl (hidx.lt_succ l) (t + 1) (by omega) (by omega)
        exact h1.symm.trans h2
      exact hw2_const.symm
    · have h1 : newIdx l = idx l := by dsimp [newIdx]; split_ifs <;> omega
      have h2 : newIdx (l + 1) = idx l + 1 := by dsimp [newIdx]; split_ifs <;> omega
      have h1' : newIdx' l = idx' l := by dsimp [newIdx']; split_ifs <;> omega
      have h2' : newIdx' (l + 1) = T + 1 := by dsimp [newIdx']; split_ifs <;> omega
      have hm_eq : m = idx l := by omega
      simp only [u₂, hm_eq, lt_self_iff_false, ↓reduceIte]
      have hw2_const : w₂ m' = w₂ (idx' l) := by
        refine adj_const_on_interval (b := T) (fun t ht1 ht2 ↦ ?_) m' (by omega) (by omega)
        apply hadj t (by omega)
        exact (hconst t ht1).trans (hconst (t + 1) (by omega)).symm
      exact hw2_const.symm
    · have hnot : ¬ l ≤ L := by omega
      simp only [newIdx, hnot, ↓reduceIte] at hm
      simp only [newIdx', hnot, ↓reduceIte] at hm'
      have hm_gt : idx L < m := by omega
      have hm_ne : m ≠ idx L := ne_of_gt hm_gt
      have hnot_lt : ¬ m < idx L := Nat.not_lt.mpr hm_gt.le
      simp only [u₂, hnot_lt, ↓reduceIte, hm_ne]
      have hw2_const : w₂ m' = w₂ (T + 1) := by
        refine adj_const_on_interval (b := m') (fun t ht1 ht2 ↦ ?_) m' (by omega) le_rfl
        apply hadj t (by omega)
        exact (hconst t (by omega)).trans (hconst (t + 1) (by omega)).symm
      exact hw2_const.symm

/-- Lifting a trace `u₁` stuttering-equivalent to `w₁ = P ∘ w₂` when `w₁` has an infinite
constant tail from `K` onwards and `w₂` has at most one split at `T ≥ K`. -/
theorem StutterEquiv.lift_of_same_adj_eq_tail_split {α β : Type*} (P : β → α)
    {u₁ w₁ : ℕ → α} {w₂ : ℕ → β} {K T : ℕ}
    (hKT : K ≤ T)
    (hP : ∀ t, P (w₂ t) = w₁ t)
    (hconst : ∀ t ≥ K, w₁ t = w₁ K)
    (hadj : ∀ t, t ≠ T → w₁ t = w₁ (t + 1) → w₂ t = w₂ (t + 1))
    (hse : StutterEquiv u₁ w₁) :
    ∃ u₂ : ℕ → β, (∀ m, P (u₂ m) = u₁ m) ∧ StutterEquiv u₂ w₂ := by
  rw [stutterEquiv_iff_partition] at hse
  obtain ⟨idx, idx', hidx, hidx', hb⟩ := hse
  obtain ⟨L, hL1, hL2⟩ := hidx'.exists_block K
  have hconstL : ∀ t ≥ idx' L, w₁ t = w₁ (idx' L) := fun t ht ↦ by
    have hK_eq : w₁ K = w₁ (idx' L) := by
      have h1 := hb L (idx L) le_rfl (hidx.lt_succ L) K hL1 hL2
      have h2 := hb L (idx L) le_rfl (hidx.lt_succ L) (idx' L) le_rfl (hidx'.lt_succ L)
      exact h1.symm.trans h2
    by_cases ht2 : t < idx' (L + 1)
    · have h1 := hb L (idx L) le_rfl (hidx.lt_succ L) t ht ht2
      have h2 := hb L (idx L) le_rfl (hidx.lt_succ L) (idx' L) le_rfl (hidx'.lt_succ L)
      exact h1.symm.trans h2
    · exact (hconst t (by omega)).trans hK_eq
  exact StutterEquiv.lift_of_same_adj_eq_tail_split_at P hidx hidx' hb (le_trans hL1 hKT) hP
    hconstL hadj

end StutterEquiv

/-! ### Functoriality of LTL formulas and next-free LTL (`LTL\X`) -/

section NextFreeLTL

/-- Rename atomic propositions along `f : AP₁ → AP₂` in an `LTL.Formula`. -/
def mapFormula {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) : LTL.Formula AP₁ → LTL.Formula AP₂
  | .top => .top
  | .bot => .bot
  | .atom p => .atom (f p)
  | .and φ ψ => .and (mapFormula f φ) (mapFormula f ψ)
  | .or φ ψ => .or (mapFormula f φ) (mapFormula f ψ)
  | .neg φ => .neg (mapFormula f φ)
  | .next φ => .next (mapFormula f φ)
  | .untilOp φ ψ => .untilOp (mapFormula f φ) (mapFormula f ψ)

@[simp, grind =] theorem mapFormula_top {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) :
    mapFormula f .top = .top := rfl

@[simp, grind =] theorem mapFormula_bot {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) :
    mapFormula f .bot = .bot := rfl

@[simp, grind =] theorem mapFormula_atom {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (p : AP₁) :
    mapFormula f (.atom p) = .atom (f p) := rfl

@[simp, grind =] theorem mapFormula_and {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ ψ : LTL.Formula AP₁) :
    mapFormula f (φ.and ψ) = (mapFormula f φ).and (mapFormula f ψ) := rfl

@[simp, grind =] theorem mapFormula_or {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ ψ : LTL.Formula AP₁) :
    mapFormula f (φ.or ψ) = (mapFormula f φ).or (mapFormula f ψ) := rfl

@[simp, grind =] theorem mapFormula_neg {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ : LTL.Formula AP₁) :
    mapFormula f φ.neg = (mapFormula f φ).neg := rfl

@[simp, grind =] theorem mapFormula_next {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ : LTL.Formula AP₁) :
    mapFormula f φ.next = (mapFormula f φ).next := rfl

@[simp, grind =] theorem mapFormula_untilOp {AP₁ AP₂ : Type*} (f : AP₁ → AP₂)
    (φ ψ : LTL.Formula AP₁) :
    mapFormula f (φ.untilOp ψ) = (mapFormula f φ).untilOp (mapFormula f ψ) := rfl

@[simp, grind =] theorem mapFormula_imp {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ ψ : LTL.Formula AP₁) :
    mapFormula f (φ.imp ψ) = (mapFormula f φ).imp (mapFormula f ψ) := rfl

@[simp, grind =] theorem mapFormula_release {AP₁ AP₂ : Type*} (f : AP₁ → AP₂)
    (φ ψ : LTL.Formula AP₁) :
    mapFormula f (φ.release ψ) = (mapFormula f φ).release (mapFormula f ψ) := rfl

@[simp, grind =] theorem mapFormula_always {AP₁ AP₂ : Type*} (f : AP₁ → AP₂)
    (φ : LTL.Formula AP₁) :
    mapFormula f φ.always = (mapFormula f φ).always := rfl

@[simp, grind =] theorem mapFormula_eventually {AP₁ AP₂ : Type*} (f : AP₁ → AP₂)
    (φ : LTL.Formula AP₁) :
    mapFormula f φ.eventually = (mapFormula f φ).eventually := rfl

@[simp, grind =]
theorem mapFormula_conjList {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (fs : List (LTL.Formula AP₁)) :
    mapFormula f (LTL.Formula.conjList fs) = LTL.Formula.conjList (fs.map (mapFormula f)) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    cases rest with
    | nil => rfl
    | cons ψ rest' =>
      change (mapFormula f φ).and (mapFormula f (LTL.Formula.conjList (ψ :: rest'))) =
        (mapFormula f φ).and (LTL.Formula.conjList ((ψ :: rest').map (mapFormula f)))
      rw [ih]

@[simp, grind =]
theorem mapFormula_disjList {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (fs : List (LTL.Formula AP₁)) :
    mapFormula f (LTL.Formula.disjList fs) = LTL.Formula.disjList (fs.map (mapFormula f)) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    cases rest with
    | nil => rfl
    | cons ψ rest' =>
      change (mapFormula f φ).or (mapFormula f (LTL.Formula.disjList (ψ :: rest'))) =
        (mapFormula f φ).or (LTL.Formula.disjList ((ψ :: rest').map (mapFormula f)))
      rw [ih]

@[simp]
theorem mapFormula_id {AP : Type*} (φ : LTL.Formula AP) : mapFormula id φ = φ := by
  induction φ with
  | top | bot | atom _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | untilOp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | next _ ih => simp [ih]

theorem mapFormula_comp {AP₁ AP₂ AP₃ : Type*} (g : AP₂ → AP₃) (f : AP₁ → AP₂)
    (φ : LTL.Formula AP₁) :
    mapFormula (g ∘ f) φ = mapFormula g (mapFormula f φ) := by
  induction φ with
  | top | bot | atom _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | untilOp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | next _ ih => simp [ih]

/-- Satisfaction of a mapped formula `mapFormula f φ` pulls back along `f`. -/
@[simp]
theorem satisfies_mapFormula {α AP₁ AP₂ : Type*} (val : α → AP₂ → Prop)
    (f : AP₁ → AP₂) (u : ℕ → α) (φ : LTL.Formula AP₁) :
    LTL.Formula.Satisfies val u (mapFormula f φ) ↔
      LTL.Formula.Satisfies (fun s p ↦ val s (f p)) u φ := by
  induction φ generalizing u with
  | top | bot | atom _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | next _ ih => simp [ih]
  | untilOp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Predicate characterizing formulas in `LTL\X` (containing no `next` operator). -/
def IsNextFree {AP : Type*} : LTL.Formula AP → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .and φ ψ => IsNextFree φ ∧ IsNextFree ψ
  | .or φ ψ => IsNextFree φ ∧ IsNextFree ψ
  | .neg φ => IsNextFree φ
  | .next _ => False
  | .untilOp φ ψ => IsNextFree φ ∧ IsNextFree ψ

@[simp, grind =] theorem isNextFree_top {AP : Type*} :
    IsNextFree (.top : LTL.Formula AP) ↔ True := Iff.rfl

@[simp, grind =] theorem isNextFree_bot {AP : Type*} :
    IsNextFree (.bot : LTL.Formula AP) ↔ True := Iff.rfl

@[simp, grind =] theorem isNextFree_atom {AP : Type*} (p : AP) :
    IsNextFree (.atom p) ↔ True := Iff.rfl

@[simp, grind =] theorem isNextFree_and {AP : Type*} (φ ψ : LTL.Formula AP) :
    IsNextFree (φ.and ψ) ↔ IsNextFree φ ∧ IsNextFree ψ := Iff.rfl

@[simp, grind =] theorem isNextFree_or {AP : Type*} (φ ψ : LTL.Formula AP) :
    IsNextFree (φ.or ψ) ↔ IsNextFree φ ∧ IsNextFree ψ := Iff.rfl

@[simp, grind =] theorem isNextFree_neg {AP : Type*} (φ : LTL.Formula AP) :
    IsNextFree φ.neg ↔ IsNextFree φ := Iff.rfl

@[simp, grind =] theorem isNextFree_next {AP : Type*} (φ : LTL.Formula AP) :
    IsNextFree φ.next ↔ False := Iff.rfl

@[simp, grind =] theorem isNextFree_untilOp {AP : Type*} (φ ψ : LTL.Formula AP) :
    IsNextFree (φ.untilOp ψ) ↔ IsNextFree φ ∧ IsNextFree ψ := Iff.rfl

@[simp] theorem isNextFree_imp {AP : Type*} (φ ψ : LTL.Formula AP) :
    IsNextFree (φ.imp ψ) ↔ IsNextFree φ ∧ IsNextFree ψ := by
  rw [LTL.Formula.imp_def]; simp

@[simp] theorem isNextFree_release {AP : Type*} (φ ψ : LTL.Formula AP) :
    IsNextFree (φ.release ψ) ↔ IsNextFree φ ∧ IsNextFree ψ := by
  rw [LTL.Formula.release_def]; simp

@[simp] theorem isNextFree_always {AP : Type*} (φ : LTL.Formula AP) :
    IsNextFree φ.always ↔ IsNextFree φ := by
  rw [LTL.Formula.always_def]; simp

@[simp] theorem isNextFree_eventually {AP : Type*} (φ : LTL.Formula AP) :
    IsNextFree φ.eventually ↔ IsNextFree φ := by
  rw [LTL.Formula.eventually_def]; simp

@[simp]
theorem isNextFree_conjList {AP : Type*} (fs : List (LTL.Formula AP)) :
    IsNextFree (LTL.Formula.conjList fs) ↔ ∀ φ ∈ fs, IsNextFree φ := by
  induction fs with
  | nil =>
    change IsNextFree .top ↔ _
    simp
  | cons φ rest ih =>
    cases rest with
    | nil =>
      change IsNextFree φ ↔ _
      simp
    | cons ψ rest' =>
      change IsNextFree (φ.and (LTL.Formula.conjList (ψ :: rest'))) ↔ _
      simp only [isNextFree_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp]
theorem isNextFree_disjList {AP : Type*} (fs : List (LTL.Formula AP)) :
    IsNextFree (LTL.Formula.disjList fs) ↔ ∀ φ ∈ fs, IsNextFree φ := by
  induction fs with
  | nil =>
    change IsNextFree .bot ↔ _
    simp
  | cons φ rest ih =>
    cases rest with
    | nil =>
      change IsNextFree φ ↔ _
      simp
    | cons ψ rest' =>
      change IsNextFree (φ.or (LTL.Formula.disjList (ψ :: rest'))) ↔ _
      simp only [isNextFree_or, ih, List.mem_cons, forall_eq_or_imp]

@[simp]
theorem isNextFree_mapFormula {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (φ : LTL.Formula AP₁) :
    IsNextFree (mapFormula f φ) ↔ IsNextFree φ := by
  induction φ with
  | top | bot | atom _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | untilOp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | next _ ih => simp [ih]

private theorem untilOp_stutter_iff {α₁ α₂ AP : Type*}
    {val₁ : α₁ → AP → Prop} {val₂ : α₂ → AP → Prop} {φ ψ : LTL.Formula AP}
    (ihφ : ∀ t₁ t₂, StutterEquiv (fun n p ↦ val₁ (t₁ n) p) (fun n p ↦ val₂ (t₂ n) p) →
      (LTL.Formula.Satisfies val₁ t₁ φ ↔ LTL.Formula.Satisfies val₂ t₂ φ))
    (ihψ : ∀ t₁ t₂, StutterEquiv (fun n p ↦ val₁ (t₁ n) p) (fun n p ↦ val₂ (t₂ n) p) →
      (LTL.Formula.Satisfies val₁ t₁ ψ ↔ LTL.Formula.Satisfies val₂ t₂ ψ))
    {u₁ : ℕ → α₁} {u₂ : ℕ → α₂}
    (hse : StutterEquiv (fun n p ↦ val₁ (u₁ n) p) (fun n p ↦ val₂ (u₂ n) p)) :
    LTL.Formula.Satisfies val₁ u₁ (φ.untilOp ψ) ↔
      LTL.Formula.Satisfies val₂ u₂ (φ.untilOp ψ) := by
  rw [stutterEquiv_iff_partition] at hse
  obtain ⟨idx, idx', hidx, hidx', hb⟩ := hse
  simp only [LTL.Formula.satisfies_untilOp]
  constructor
  · rintro ⟨i, hψ, hφ⟩
    obtain ⟨l, hl1, hl2⟩ := hidx.exists_block i
    refine ⟨idx' l, ?_, fun j' hj' ↦ ?_⟩
    · exact (ihψ _ _ (StutterEquiv.suffix_matched_mem_both hidx hidx' hb hl1 hl2 le_rfl
        (hidx'.lt_succ l))).mp hψ
    · obtain ⟨k, hk1, hk2⟩ := hidx'.exists_block j'
      have hkl : k < l := hidx'.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hk1 hj')
      have hlt_i : idx k < i := by
        have : idx (k + 1) ≤ idx l := hidx.mono (Nat.succ_le_of_lt hkl)
        have : idx k < idx (k + 1) := hidx.lt_succ k
        omega
      exact (ihφ _ _ (StutterEquiv.suffix_matched_mem_both hidx hidx' hb le_rfl (hidx.lt_succ k)
        hk1 hk2)).mp (hφ (idx k) hlt_i)
  · rintro ⟨i', hψ, hφ⟩
    obtain ⟨l, hl1, hl2⟩ := hidx'.exists_block i'
    refine ⟨idx l, ?_, fun j hj ↦ ?_⟩
    · exact (ihψ _ _ (StutterEquiv.suffix_matched_mem_both hidx hidx' hb le_rfl (hidx.lt_succ l)
        hl1 hl2)).mpr hψ
    · obtain ⟨k, hk1, hk2⟩ := hidx.exists_block j
      have hkl : k < l := hidx.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hk1 hj)
      have hlt_i' : idx' k < i' := by
        have : idx' (k + 1) ≤ idx' l := hidx'.mono (Nat.succ_le_of_lt hkl)
        have : idx' k < idx' (k + 1) := hidx'.lt_succ k
        omega
      exact (ihφ _ _ (StutterEquiv.suffix_matched_mem_both hidx hidx' hb hk1 hk2 le_rfl
        (hidx'.lt_succ k))).mpr (hφ (idx' k) hlt_i')

private theorem satisfies_congr_of_stutterEquiv_aux {α₁ α₂ AP : Type*} (φ : LTL.Formula AP)
    (hxf : IsNextFree φ) (val₁ : α₁ → AP → Prop) (val₂ : α₂ → AP → Prop) :
    ∀ (u₁ : ℕ → α₁) (u₂ : ℕ → α₂),
      StutterEquiv (fun n p ↦ val₁ (u₁ n) p) (fun n p ↦ val₂ (u₂ n) p) →
      (LTL.Formula.Satisfies val₁ u₁ φ ↔ LTL.Formula.Satisfies val₂ u₂ φ) := by
  induction φ with
  | top | bot => intro _ _ _; simp
  | atom p =>
    intro u₁ u₂ hse
    simpa using iff_of_eq (congrFun hse.head_eq p)
  | and φ ψ ih₁ ih₂ =>
    simp only [isNextFree_and] at hxf
    intro u₁ u₂ hse
    simp [ih₁ hxf.1 u₁ u₂ hse, ih₂ hxf.2 u₁ u₂ hse]
  | or φ ψ ih₁ ih₂ =>
    simp only [isNextFree_or] at hxf
    intro u₁ u₂ hse
    simp [ih₁ hxf.1 u₁ u₂ hse, ih₂ hxf.2 u₁ u₂ hse]
  | neg φ ih =>
    simp only [isNextFree_neg] at hxf
    intro u₁ u₂ hse
    simp [ih hxf u₁ u₂ hse]
  | next _ => simp at hxf
  | untilOp φ ψ ih₁ ih₂ =>
    simp only [isNextFree_untilOp] at hxf
    intro u₁ u₂ hse
    exact untilOp_stutter_iff (ih₁ hxf.1) (ih₂ hxf.2) hse

/-- Every next-free LTL formula is invariant under stuttering equivalence of atomic-proposition
observation traces. -/
theorem IsNextFree.satisfies_congr_of_stutterEquiv {α₁ α₂ AP : Type*}
    {val₁ : α₁ → AP → Prop} {val₂ : α₂ → AP → Prop}
    {u₁ : ℕ → α₁} {u₂ : ℕ → α₂} {φ : LTL.Formula AP} (hxf : IsNextFree φ)
    (hse : StutterEquiv (fun n p ↦ val₁ (u₁ n) p) (fun n p ↦ val₂ (u₂ n) p)) :
    LTL.Formula.Satisfies val₁ u₁ φ ↔ LTL.Formula.Satisfies val₂ u₂ φ :=
  satisfies_congr_of_stutterEquiv_aux φ hxf val₁ val₂ u₁ u₂ hse

/-- Every next-free LTL formula is invariant under stuttering equivalence of state traces under
the same valuation. -/
theorem IsNextFree.satisfies_congr_of_stutterEquiv_trace {α AP : Type*}
    (val : α → AP → Prop) {u₁ u₂ : ℕ → α} {φ : LTL.Formula AP} (hxf : IsNextFree φ)
    (hse : StutterEquiv u₁ u₂) :
    LTL.Formula.Satisfies val u₁ φ ↔ LTL.Formula.Satisfies val u₂ φ :=
  hxf.satisfies_congr_of_stutterEquiv (hse.map val)

/-- Benchmark showing `.next (.atom p)` is not stuttering invariant. -/
theorem exists_not_stutterInvariant_next {AP : Type*} (p : AP) :
    ∃ u₁ u₂ : ℕ → Bool, StutterEquiv u₁ u₂ ∧
      ¬ LTL.Formula.Satisfies (fun b _ ↦ b = true) u₁ (.next (.atom p)) ∧
      LTL.Formula.Satisfies (fun b _ ↦ b = true) u₂ (.next (.atom p)) := by
  let u₁ : ℕ → Bool := fun n ↦ decide (n = 0)
  let u₂ : ℕ → Bool := fun n ↦ if n ≤ 0 then u₁ n else u₁ (n - 1)
  refine ⟨u₁, u₂, stutterEquiv_insert_dup u₁ 0, ?_, ?_⟩
  · simp [LTL.Formula.satisfies_next, LTL.Formula.satisfies_atom, LTL.suffix_apply, u₁]
  · simp [LTL.Formula.satisfies_next, LTL.Formula.satisfies_atom, LTL.suffix_apply, u₂, u₁]

end NextFreeLTL

/-! ### Indexed finite conjunctions and quantifier-movement lemmas -/

section IndexedConjunctions

/-- Finite conjunction `⋀_{i : Fin N} ω i`. -/
def finAllConj {AP : Type*} (N : ℕ) (ω : Fin N → LTL.Formula AP) : LTL.Formula AP :=
  LTL.Formula.conjList ((List.finRange N).map ω)

/-- Definitional unfolding of `finAllConj`. -/
lemma finAllConj_def {AP : Type*} (N : ℕ) (ω : Fin N → LTL.Formula AP) :
    finAllConj N ω = LTL.Formula.conjList ((List.finRange N).map ω) := rfl

/-- Finite conjunction `⋀_{i ≠ j} ψ i j` over ordered distinct pairs `(i, j)` in `Fin N`. -/
def finNeqConj {AP : Type*} (N : ℕ) (ψ : Fin N → Fin N → LTL.Formula AP) : LTL.Formula AP :=
  LTL.Formula.conjList
    ((List.finRange N).flatMap fun i ↦
      ((List.finRange N).filter fun j ↦ decide (i ≠ j)).map fun j ↦ ψ i j)

/-- Definitional unfolding of `finNeqConj`. -/
lemma finNeqConj_def {AP : Type*} (N : ℕ) (ψ : Fin N → Fin N → LTL.Formula AP) :
    finNeqConj N ψ = LTL.Formula.conjList
      ((List.finRange N).flatMap fun i ↦
        ((List.finRange N).filter fun j ↦ decide (i ≠ j)).map fun j ↦ ψ i j) := rfl

/-- Finite conjunction `⋀_{i, j : Fin N} μ i j` over all pairs `(i, j)`. -/
def finPairConj {AP : Type*} (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) : LTL.Formula AP :=
  LTL.Formula.conjList
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ μ i j)

/-- Definitional unfolding of `finPairConj`. -/
lemma finPairConj_def {AP : Type*} (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    finPairConj N μ = LTL.Formula.conjList
      ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ μ i j) := rfl

@[simp]
theorem satisfies_finAllConj {α AP : Type*} (val : α → AP → Prop) (π : ℕ → α)
    (N : ℕ) (ω : Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finAllConj N ω) ↔
      ∀ i : Fin N, LTL.Formula.Satisfies val π (ω i) := by
  simp [finAllConj, LTL.Formula.satisfies_conjList]

@[simp]
theorem satisfies_finNeqConj {α AP : Type*} (val : α → AP → Prop) (π : ℕ → α)
    (N : ℕ) (ψ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finNeqConj N ψ) ↔
      ∀ i j : Fin N, i ≠ j → LTL.Formula.Satisfies val π (ψ i j) := by
  simp only [finNeqConj, LTL.Formula.satisfies_conjList, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h i j hij ↦ h (ψ i j) ⟨i, j, hij, rfl⟩, fun h _ ⟨i, j, hij, heq⟩ ↦ heq ▸ h i j hij⟩

@[simp]
theorem satisfies_finPairConj {α AP : Type*} (val : α → AP → Prop) (π : ℕ → α)
    (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ) ↔
      ∀ i j : Fin N, LTL.Formula.Satisfies val π (μ i j) := by
  simp only [finPairConj, LTL.Formula.satisfies_conjList, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact ⟨fun h i j ↦ h (μ i j) ⟨i, j, rfl⟩, fun h _ ⟨i, j, heq⟩ ↦ heq ▸ h i j⟩

@[simp]
theorem isNextFree_finAllConj {AP : Type*} (N : ℕ) (ω : Fin N → LTL.Formula AP) :
    IsNextFree (finAllConj N ω) ↔ ∀ i : Fin N, IsNextFree (ω i) := by
  simp [finAllConj]

@[simp]
theorem isNextFree_finNeqConj {AP : Type*} (N : ℕ) (ψ : Fin N → Fin N → LTL.Formula AP) :
    IsNextFree (finNeqConj N ψ) ↔ ∀ i j : Fin N, i ≠ j → IsNextFree (ψ i j) := by
  simp only [finNeqConj, isNextFree_conjList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h i j hij ↦ h (ψ i j) ⟨i, j, hij, rfl⟩, fun h _ ⟨i, j, hij, heq⟩ ↦ heq ▸ h i j hij⟩

@[simp]
theorem isNextFree_finPairConj {AP : Type*} (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    IsNextFree (finPairConj N μ) ↔ ∀ i j : Fin N, IsNextFree (μ i j) := by
  simp only [finPairConj, isNextFree_conjList, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact ⟨fun h i j ↦ h (μ i j) ⟨i, j, rfl⟩, fun h _ ⟨i, j, heq⟩ ↦ heq ▸ h i j⟩

@[simp]
theorem mapFormula_finAllConj {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (N : ℕ)
    (ω : Fin N → LTL.Formula AP₁) :
    mapFormula f (finAllConj N ω) = finAllConj N (fun i ↦ mapFormula f (ω i)) := by
  simp [finAllConj, List.map_map, Function.comp_def]

@[simp]
theorem mapFormula_finNeqConj {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (N : ℕ)
    (ψ : Fin N → Fin N → LTL.Formula AP₁) :
    mapFormula f (finNeqConj N ψ) = finNeqConj N (fun i j ↦ mapFormula f (ψ i j)) := by
  simp [finNeqConj, List.map_flatMap, List.map_map, Function.comp_def]

@[simp]
theorem mapFormula_finPairConj {AP₁ AP₂ : Type*} (f : AP₁ → AP₂) (N : ℕ)
    (μ : Fin N → Fin N → LTL.Formula AP₁) :
    mapFormula f (finPairConj N μ) = finPairConj N (fun i j ↦ mapFormula f (μ i j)) := by
  simp [finPairConj, List.map_flatMap, List.map_map, Function.comp_def]

/-- Quantifier-movement equivalence over traces for a single-index finite conjunction. -/
theorem forall_satisfies_finAllConj_iff {α AP : Type*} (val : α → AP → Prop)
    (Path : Set (ℕ → α)) (N : ℕ) (ω : Fin N → LTL.Formula AP) :
    (∀ π ∈ Path, LTL.Formula.Satisfies val π (finAllConj N ω)) ↔
      ∀ i : Fin N, ∀ π ∈ Path, LTL.Formula.Satisfies val π (ω i) := by
  simp only [satisfies_finAllConj]
  exact ⟨fun h i π hπ ↦ h π hπ i, fun h π hπ i ↦ h i π hπ⟩

/-- Quantifier-movement equivalence over traces for a distinct-pair finite conjunction. -/
theorem forall_satisfies_finNeqConj_iff {α AP : Type*} (val : α → AP → Prop)
    (Path : Set (ℕ → α)) (N : ℕ) (ψ : Fin N → Fin N → LTL.Formula AP) :
    (∀ π ∈ Path, LTL.Formula.Satisfies val π (finNeqConj N ψ)) ↔
      ∀ i j : Fin N, i ≠ j → ∀ π ∈ Path, LTL.Formula.Satisfies val π (ψ i j) := by
  simp only [satisfies_finNeqConj]
  exact ⟨fun h i j hij π hπ ↦ h π hπ i j hij, fun h π hπ i j hij ↦ h i j hij π hπ⟩

/-- Quantifier-movement equivalence over traces for an unrestricted two-index finite
conjunction. -/
theorem forall_satisfies_finPairConj_iff {α AP : Type*} (val : α → AP → Prop)
    (Path : Set (ℕ → α)) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    (∀ π ∈ Path, LTL.Formula.Satisfies val π (finPairConj N μ)) ↔
      ∀ i j : Fin N, ∀ π ∈ Path, LTL.Formula.Satisfies val π (μ i j) := by
  simp only [satisfies_finPairConj]
  exact ⟨fun h i j π hπ ↦ h π hπ i j, fun h π hπ i j ↦ h i j π hπ⟩

/-- `◇ □ (⋀_{i, j} μ i j)` is next-free whenever every `μ i j` is next-free. -/
theorem isNextFree_eventually_always_finPairConj {AP : Type*} (N : ℕ)
    (μ : Fin N → Fin N → LTL.Formula AP) (hμ : ∀ i j : Fin N, IsNextFree (μ i j)) :
    IsNextFree (finPairConj N μ).always.eventually := by
  simp [hμ]

/-- `⋀_{i, j} ◇ □ (μ i j)` is next-free whenever every `μ i j` is next-free. -/
theorem isNextFree_finPairConj_eventually_always {AP : Type*} (N : ℕ)
    (μ : Fin N → Fin N → LTL.Formula AP) (hμ : ∀ i j : Fin N, IsNextFree (μ i j)) :
    IsNextFree (finPairConj N (fun i j ↦ (μ i j).always.eventually)) := by
  simp [hμ]

private def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

private lemma le_listMax {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih hy) (le_max_right _ _)

/-- Distributivity of `◇ □` over finite conjunctions `⋀_{i, j : Fin N} μ i j`. -/
theorem satisfies_eventually_always_finPairConj_iff {α AP : Type*} (val : α → AP → Prop)
    (π : ℕ → α) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ).always.eventually ↔
      LTL.Formula.Satisfies val π (finPairConj N (fun i j ↦ (μ i j).always.eventually)) := by
  classical
  simp only [LTL.Formula.satisfies_eventually_always, satisfies_finPairConj]
  constructor
  · rintro ⟨l₀, hl₀⟩ i j
    exact ⟨l₀, fun m hm ↦ hl₀ m hm i j⟩
  · intro h
    let bound : Fin N → Fin N → ℕ := fun i j ↦ Classical.choose (h i j)
    have hbound : ∀ i j m, bound i j ≤ m →
        LTL.Formula.Satisfies val (LTL.suffix π m) (μ i j) :=
      fun i j ↦ Classical.choose_spec (h i j)
    let L : ℕ := listMax
      ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ bound i j)
    refine ⟨L, fun m hm i j ↦ hbound i j m (le_trans (le_listMax ?_) hm)⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, rfl⟩

/-- Distributivity of `□` over finite conjunctions `⋀_{i, j : Fin N} μ i j`. -/
theorem satisfies_always_finPairConj_iff {α AP : Type*} (val : α → AP → Prop)
    (π : ℕ → α) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ).always ↔
      LTL.Formula.Satisfies val π (finPairConj N (fun i j ↦ (μ i j).always)) := by
  simp only [LTL.Formula.satisfies_always, satisfies_finPairConj]
  exact ⟨fun h i j m ↦ h m i j, fun h m i j ↦ h i j m⟩

/-- Splitting a finite pair conjunction into diagonal (`i = j`) and off-diagonal (`i ≠ j`)
parts. -/
theorem satisfies_finPairConj_iff_diag_and_neq {α AP : Type*} (val : α → AP → Prop)
    (π : ℕ → α) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ) ↔
      LTL.Formula.Satisfies val π (finAllConj N (fun i ↦ μ i i)) ∧
      LTL.Formula.Satisfies val π (finNeqConj N μ) := by
  simp only [satisfies_finPairConj, satisfies_finAllConj, satisfies_finNeqConj]
  constructor
  · intro h
    exact ⟨fun i ↦ h i i, fun i j _ ↦ h i j⟩
  · rintro ⟨hd, hne⟩ i j
    by_cases hij : i = j
    · subst hij
      exact hd i
    · exact hne i j hij

/-- Splitting `◇ □ (⋀_{i, j} μ i j)` into diagonal `◇ □` and off-diagonal `◇ □` parts. -/
theorem satisfies_eventually_always_finPairConj_split_iff {α AP : Type*}
    (val : α → AP → Prop) (π : ℕ → α) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ).always.eventually ↔
      LTL.Formula.Satisfies val π (finAllConj N (fun i ↦ (μ i i).always.eventually)) ∧
      LTL.Formula.Satisfies val π (finNeqConj N (fun i j ↦ (μ i j).always.eventually)) := by
  rw [satisfies_eventually_always_finPairConj_iff, satisfies_finPairConj_iff_diag_and_neq]

/-- Splitting `□ (⋀_{i, j} μ i j)` into diagonal `□` and off-diagonal `□` parts. -/
theorem satisfies_always_finPairConj_split_iff {α AP : Type*}
    (val : α → AP → Prop) (π : ℕ → α) (N : ℕ) (μ : Fin N → Fin N → LTL.Formula AP) :
    LTL.Formula.Satisfies val π (finPairConj N μ).always ↔
      LTL.Formula.Satisfies val π (finAllConj N (fun i ↦ (μ i i).always)) ∧
      LTL.Formula.Satisfies val π (finNeqConj N (fun i j ↦ (μ i j).always)) := by
  rw [satisfies_always_finPairConj_iff, satisfies_finPairConj_iff_diag_and_neq]

end IndexedConjunctions

end Papers.arxiv_2112_08826

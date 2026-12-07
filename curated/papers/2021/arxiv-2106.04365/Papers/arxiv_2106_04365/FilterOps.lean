module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "RobustBF: A
   High Accuracy and Memory Efficient 2D Bloom Filter", arXiv:2106.04365,
   https://arxiv.org/abs/2106.04365. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2106_04365.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# RobustBF: Filter Operations, Test Cases, Accuracy, and Deletion Counterexample

Algebraic laws and correctness theorems for the 2D Bloom filter (`2DBF` / `robustBF`) from
Section 2.2 (`main.tex:137-160`), test-case definitions from Section 3.1 (Definitions 1–4,
`def6`–`def9`, `main.tex:183-197`), accuracy/FPP identities from Section 3.3–3.4
(`main.tex:374, 556, 579`), bridge to `Cslib.DataStructure.ApproximateMembership`, and a
compiling counterexample showing that XOR deletion (Eq. 2) can introduce false negatives on
hash-colliding keys (`main.tex:151-154` vs. `main.tex:374`).

## Main definitions

* `Papers.arxiv_2106_04365.IsSameSet`, `IsMixedSet`, `IsDisjointSet`, `RandomQueryDist`:
  the four query test-case families from Section 3.1 (`def6`–`def9`).
* `Papers.arxiv_2106_04365.truePositives`, `falsePositives`, `falseNegatives`, `trueNegatives`,
  `queryFPP`, `queryAccuracy`: membership-filter classification counts, false-positive rate, and
  accuracy.

## Main results

* `Papers.arxiv_2106_04365.TwoDBloomFilter.insertHash_comm`, `insertHash_idem`,
  `bitAt_insertKey_comm`, `bitAt_insertKey_idem`, `insertList_empty_zero_false_negatives`:
  commutativity, idempotence, and zero false negatives for insert-only 2D Bloom filters.
* `Papers.arxiv_2106_04365.TwoDBloomFilter.noFalseNegatives_execOps_of_insertQueryOnly`:
  `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` holds for all insert/query
  operation sequences.
* `Papers.arxiv_2106_04365.TwoDBloomFilter.exists_false_negative_after_delete`: concrete prime-
  dimension counterexample demonstrating that XOR deletion (Eq. 2) can produce a false negative.
* `Papers.arxiv_2106_04365.queryAccuracy_eq_one_sub_queryFPP`,
  `queryFPP_eq_zero_of_isSameSet`, `queryAccuracy_insertList_eq_one_of_isSameSet`: exact
  accuracy identity `A = 1 - FPP` (`main.tex:374`) and 0 FPP / 100% accuracy on Same Set.
-/

public section

namespace Papers.arxiv_2106_04365

open Cslib.DataStructure
open Cslib.DataStructure.ApproximateMembership

namespace TwoDBloomFilter

/-! ## Algebraic Laws of Equations (1)–(3) -/

/-- Single-hash insertion immediately satisfies single-hash lookup (`main.tex:146-160`). -/
theorem lookupHash_insertHash_self {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ) :
    (B.insertHash β hX hY hβ h).lookupHash β hX hY hβ h = true := by
  rw [lookupHash_eq_bitAt _ hX hY hβ hβw h, bitAt_insertHash B hX hY hβ hβw h]
  simp

/-- Single-hash XOR deletion clears the lookup bit to `false` (`main.tex:152-160`). -/
theorem lookupHash_deleteHash_self {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ) :
    (B.deleteHash β hX hY hβ h).lookupHash β hX hY hβ h = false := by
  rw [lookupHash_eq_bitAt _ hX hY hβ hβw h, bitAt_deleteHash B hX hY hβ hβw h]
  simp

/-- Single-hash insertion is idempotent on all `w`-bit cells. -/
theorem insertHash_idem {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) :
    (B.insertHash β hX hY hβ h).insertHash β hX hY hβ h = B.insertHash β hX hY hβ h := by
  apply TwoDBloomFilter.ext
  funext i j
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [insertHash_cell]
  set addr := hashAddress X Y β hX hY hβ h
  by_cases hij : i = addr.1 ∧ j = addr.2.1
  · simp [hij, cellInsert_getLsbD _ hb]
  · simp [hij]

/-- Single-hash insertions commute on all `w`-bit cells. -/
theorem insertHash_comm {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h₁ h₂ : ℕ) :
    (B.insertHash β hX hY hβ h₁).insertHash β hX hY hβ h₂ =
      (B.insertHash β hX hY hβ h₂).insertHash β hX hY hβ h₁ := by
  apply TwoDBloomFilter.ext
  funext i j
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [insertHash_cell]
  set a₁ := hashAddress X Y β hX hY hβ h₁
  set a₂ := hashAddress X Y β hX hY hβ h₂
  split_ifs
  · rw [cellInsert_getLsbD _ hb, cellInsert_getLsbD _ hb,
      cellInsert_getLsbD _ hb, cellInsert_getLsbD _ hb]
    cases (B.cell i j).getLsbD b <;> cases decide (b = a₁.2.2.val) <;>
      cases decide (b = a₂.2.2.val) <;> rfl
  · rfl
  · rfl
  · rfl

/-- Multi-hash insertion is idempotent on all active bits (`ρ < β ≤ w`). -/
theorem bitAt_insertKey_idem {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    ((B.insertKey β hX hY hβ hashes x).insertKey β hX hY hβ hashes x).bitAt i j ρ =
      (B.insertKey β hX hY hβ hashes x).bitAt i j ρ := by
  apply Bool.eq_iff_iff.mpr
  simp only [bitAt_insertKey_eq_true_iff _ hX hY hβ hβw hashes x, or_assoc, or_self]

/-- Multi-hash insertions of two keys commute on all active bits (`ρ < β ≤ w`). -/
theorem bitAt_insertKey_comm {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x y : α) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    ((B.insertKey β hX hY hβ hashes x).insertKey β hX hY hβ hashes y).bitAt i j ρ =
      ((B.insertKey β hX hY hβ hashes y).insertKey β hX hY hβ hashes x).bitAt i j ρ := by
  apply Bool.eq_iff_iff.mpr
  simp only [bitAt_insertKey_eq_true_iff _ hX hY hβ hβw hashes]
  tauto

/-- Multi-hash insertion immediately makes `lookupKey` return `true` (`main.tex:145-160`). -/
theorem lookupKey_insertKey_self {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) :
    (B.insertKey β hX hY hβ hashes x).lookupKey β hX hY hβ hashes x = true := by
  rw [lookupKey_eq_true_iff _ hX hY hβ hβw hashes x]
  intro r
  rw [bitAt_insertKey_eq_true_iff B hX hY hβ hβw hashes x]
  exact Or.inr ⟨r, rfl⟩

/-- Multi-hash deletion makes `lookupKey` return `false` whenever `0 < k` (`main.tex:151-160`). -/
theorem lookupKey_deleteKey_self {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (hk : 0 < k)
    (hashes : Fin k → α → ℕ) (x : α) :
    (B.deleteKey β hX hY hβ hashes x).lookupKey β hX hY hβ hashes x = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  rw [lookupKey_eq_true_iff _ hX hY hβ hβw hashes x] at htrue
  have h0 := htrue ⟨0, hk⟩
  rw [bitAt_deleteKey_eq_true_iff B hX hY hβ hβw hashes x] at h0
  exact h0.2 ⟨0, hk⟩ rfl

/-- Monotonicity of `insertKey`: bits already set to `true` remain `true`. -/
theorem bitAt_insertKey_of_bitAt {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) {i : Fin X} {j : Fin Y} {ρ : Fin β}
    (hbit : B.bitAt i j ρ = true) :
    (B.insertKey β hX hY hβ hashes x).bitAt i j ρ = true := by
  rw [bitAt_insertKey_eq_true_iff B hX hY hβ hβw hashes x]
  exact Or.inl hbit

/-- Exact bit-level characterization of `insertList` across any list of keys `xs`. -/
theorem bitAt_insertList_eq_true_iff {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.insertList β hX hY hβ hashes xs).bitAt i j ρ = true ↔
      B.bitAt i j ρ = true ∨
        ∃ x ∈ xs, ∃ r : Fin k, hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ) := by
  induction xs generalizing B with
  | nil => simp
  | cons x rest ih =>
    rw [insertList_cons, ih, bitAt_insertKey_eq_true_iff B hX hY hβ hβw hashes x]
    constructor
    · rintro ((hB | ⟨r, hr⟩) | ⟨y, hy, r, hr⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨x, List.mem_cons_self .., r, hr⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, r, hr⟩
    · rintro (hB | ⟨y, hy, r, hr⟩)
      · exact Or.inl (Or.inl hB)
      · rcases List.mem_cons.mp hy with rfl | hrest
        · exact Or.inl (Or.inr ⟨r, hr⟩)
        · exact Or.inr ⟨y, hrest, r, hr⟩

/-- Starting from `empty`, `lookupKey` returns `true` iff every hash position of `y` collides
with some hash position of some inserted element `x ∈ xs`. -/
theorem lookupKey_insertList_empty_eq_true_iff {α : Type*} {X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) (y : α) :
    ((empty X Y w).insertList β hX hY hβ hashes xs).lookupKey β hX hY hβ hashes y = true ↔
      ∀ r : Fin k, ∃ x ∈ xs, ∃ r' : Fin k,
        hashAddress X Y β hX hY hβ (hashes r' x) =
          hashAddress X Y β hX hY hβ (hashes r y) := by
  rw [lookupKey_eq_true_iff _ hX hY hβ hβw hashes y]
  constructor
  · intro h r
    have hr := h r
    rw [bitAt_insertList_eq_true_iff (empty X Y w) hX hY hβ hβw hashes xs] at hr
    simpa using hr
  · intro h r
    rw [bitAt_insertList_eq_true_iff (empty X Y w) hX hY hβ hβw hashes xs]
    exact Or.inr (h r)

/-- **Zero False Negatives (Insert-Only 2DBF)** (`main.tex:374`): any key `y` present in the
inserted list `xs` is guaranteed to pass `lookupKey`. -/
theorem insertList_empty_zero_false_negatives {α : Type*} {X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) {y : α} (hy : y ∈ xs) :
    ((empty X Y w).insertList β hX hY hβ hashes xs).lookupKey β hX hY hβ hashes y = true := by
  rw [lookupKey_insertList_empty_eq_true_iff hX hY hβ hβw hashes xs y]
  intro r
  exact ⟨y, hy, r, rfl⟩

/-- Order- and duplicate-invariance of active bits: lists with the same membership set produce
identical bit arrays across all `(i, j, ρ)` with `ρ < β ≤ w`. -/
theorem bitAt_insertList_congr {α : Type*} {X Y w β k : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) {xs ys : List α} (hmem : ∀ x, x ∈ xs ↔ x ∈ ys)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.insertList β hX hY hβ hashes xs).bitAt i j ρ =
      (B.insertList β hX hY hβ hashes ys).bitAt i j ρ := by
  apply Bool.eq_iff_iff.mpr
  rw [bitAt_insertList_eq_true_iff B hX hY hβ hβw hashes xs,
    bitAt_insertList_eq_true_iff B hX hY hβ hβw hashes ys]
  simp only [hmem]

/-! ## Bridge to `Cslib.DataStructure.ApproximateMembership` -/

/-- `execOpsFrom` always produces a transcript aligned with `ops`. -/
theorem transcriptMatches_execOpsFrom {U X Y w k : ℕ} (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → Fin U → ℕ)
    (B : TwoDBloomFilter X Y w) (ops : List (Op U)) :
    TranscriptMatches ops (execOpsFrom β hX hY hβ hashes B ops).2 := by
  induction ops generalizing B with
  | nil =>
    rw [execOpsFrom_nil]
    exact transcriptMatches_nil_right
  | cons o rest ih =>
    rw [execOpsFrom_cons]
    exact (transcriptMatches_cons o _ rest _).mpr (ih _)

/-- `execOps` always produces a transcript aligned with `ops`. -/
theorem transcriptMatches_execOps {U X Y w k : ℕ} (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → Fin U → ℕ)
    (ops : List (Op U)) :
    TranscriptMatches ops (execOps (w := w) β hX hY hβ hashes ops).2 := by
  rw [execOps_eq_execOpsFrom]
  exact transcriptMatches_execOpsFrom β hX hY hβ hashes (empty X Y w) ops

/-- Bit-level invariant along insert/query operation sequences: starting from a filter `B`
representing active set `S`, executing `ops` yields a final filter whose active bits are those
already set in `B` or hit by some key in `activeSetFrom S ops`. -/
theorem bitAt_execOpsFrom_fst_of_insertQueryOnly {U X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → Fin U → ℕ) (S : Finset (Fin U)) (B : TwoDBloomFilter X Y w)
    (hB : ∀ i j ρ, B.bitAt i j ρ = true ↔
      ∃ x ∈ S, ∃ r : Fin k, hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ))
    (ops : List (Op U)) (hiq : IsInsertQueryOnly ops)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (execOpsFrom β hX hY hβ hashes B ops).1.bitAt i j ρ = true ↔
      ∃ x ∈ activeSetFrom S ops, ∃ r : Fin k,
        hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ) := by
  induction ops generalizing S B with
  | nil =>
    simpa [execOpsFrom_nil, activeSetFrom_nil] using hB i j ρ
  | cons o rest ih =>
    rcases (isInsertQueryOnly_cons.mp hiq) with ⟨ho, hrest⟩
    rw [execOpsFrom_cons, activeSetFrom_cons]
    cases o with
    | insert u =>
      simp only [stepOp_insert, stepSet_insert]
      apply ih (insert u S) (B.insertKey β hX hY hβ hashes u) _ hrest
      intro i' j' ρ'
      rw [bitAt_insertKey_eq_true_iff B hX hY hβ hβw hashes u, hB i' j' ρ']
      simp only [Finset.mem_insert]
      constructor
      · rintro (⟨x, hx, r, hr⟩ | ⟨r, hr⟩)
        · exact ⟨x, Or.inr hx, r, hr⟩
        · exact ⟨u, Or.inl rfl, r, hr⟩
      · rintro ⟨x, rfl | hx, r, hr⟩
        · exact Or.inr ⟨r, hr⟩
        · exact Or.inl ⟨x, hx, r, hr⟩
    | delete u =>
      exact absurd rfl (ho u)
    | query u =>
      simp only [stepOp_query, stepSet_query]
      exact ih S B hB hrest

/-- Exact characterization of query responses in the transcript produced by `execOpsFrom` on any
insert/query sequence. -/
theorem execOpsFrom_snd_getElem?_of_insertQueryOnly {U X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → Fin U → ℕ) (S : Finset (Fin U)) (B : TwoDBloomFilter X Y w)
    (hB : ∀ i j ρ, B.bitAt i j ρ = true ↔
      ∃ x ∈ S, ∃ r : Fin k, hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ))
    (ops : List (Op U)) (hiq : IsInsertQueryOnly ops)
    {idx : ℕ} {u : Fin U} (hq : ops[idx]? = some (.query u)) :
    (execOpsFrom β hX hY hβ hashes B ops).2[idx]? = some ⟨.query u, true⟩ ↔
      ∀ r : Fin k, ∃ x ∈ activeSetFrom S (ops.take idx), ∃ r' : Fin k,
        hashAddress X Y β hX hY hβ (hashes r' x) =
          hashAddress X Y β hX hY hβ (hashes r u) := by
  induction ops generalizing S B idx with
  | nil =>
    simp at hq
  | cons o rest ih =>
    rcases (isInsertQueryOnly_cons.mp hiq) with ⟨ho, hrest⟩
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      simp only [execOpsFrom_cons, stepOp_query, List.getElem?_cons_zero, Option.some.injEq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and, List.take_zero, activeSetFrom_nil]
      rw [lookupKey_eq_true_iff B hX hY hβ hβw hashes u]
      constructor
      · intro h r
        exact (hB _ _ _).mp (h r)
      · intro h r
        exact (hB _ _ _).mpr (h r)
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hq
      rw [execOpsFrom_cons, List.getElem?_cons_succ, List.take_succ_cons, activeSetFrom_cons]
      cases o with
      | insert v =>
        simp only [stepOp_insert, stepSet_insert]
        apply ih (insert v S) (B.insertKey β hX hY hβ hashes v) _ hrest hq
        intro i' j' ρ'
        rw [bitAt_insertKey_eq_true_iff B hX hY hβ hβw hashes v, hB i' j' ρ']
        simp only [Finset.mem_insert]
        constructor
        · rintro (⟨x, hx, r, hr⟩ | ⟨r, hr⟩)
          · exact ⟨x, Or.inr hx, r, hr⟩
          · exact ⟨v, Or.inl rfl, r, hr⟩
        · rintro ⟨x, rfl | hx, r, hr⟩
          · exact Or.inr ⟨r, hr⟩
          · exact Or.inl ⟨x, hx, r, hr⟩
      | delete v =>
        exact absurd rfl (ho v)
      | query v =>
        simp only [stepOp_query, stepSet_query]
        exact ih S B hB hrest hq

/-- Characterization of `FalsePositiveAt` (returning `true` on a query) for `execOps` on any
insert/query operation sequence. -/
theorem falsePositiveAt_execOps_iff {U X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → Fin U → ℕ) {ops : List (Op U)} (hiq : IsInsertQueryOnly ops)
    {idx : ℕ} {u : Fin U} (hq : ops[idx]? = some (.query u)) :
    FalsePositiveAt (execOps (w := w) β hX hY hβ hashes ops).2 idx u ↔
      ∀ r : Fin k, ∃ x ∈ activeSetBefore ops idx, ∃ r' : Fin k,
        hashAddress X Y β hX hY hβ (hashes r' x) =
          hashAddress X Y β hX hY hβ (hashes r u) := by
  rw [execOps_eq_execOpsFrom]
  exact execOpsFrom_snd_getElem?_of_insertQueryOnly hX hY hβ hβw hashes ∅ (empty X Y w)
    (by intro i j ρ; simp) ops hiq hq

/-- **Pathwise Zero False Negatives (`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`)**
for `2DBF` / `robustBF` on every insert/query operation sequence (`main.tex:374`). -/
theorem noFalseNegatives_execOps_of_insertQueryOnly {U X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → Fin U → ℕ) {ops : List (Op U)} (hiq : IsInsertQueryOnly ops) :
    NoFalseNegatives ops (execOps (w := w) β hX hY hβ hashes ops).2 := by
  intro idx _hidx u hq hmem
  exact (falsePositiveAt_execOps_iff hX hY hβ hβw hashes hiq hq).mpr
    (fun r ↦ ⟨u, hmem, r, rfl⟩)

/-- **Formalization Note Counterexample (`main.tex:151-154` vs. `main.tex:374`)**:
With XOR deletion (Equation (2)) permitted on genuine prime dimensions `X = 7`, `Y = 11`,
`β = 61 ≤ 64`, deleting a distinct key `1` whose hash collides modulo `X * Y * β` with key `0`
clears the shared bit and causes a false negative on `query 0`, violating `NoFalseNegatives`
even on a `ValidOpSeq 2` operation sequence. -/
theorem exists_false_negative_after_delete :
    ∃ (hashes : Fin 1 → Fin 2 → ℕ) (ops : List (Op 2)),
      Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 61 ∧
      hashes 0 0 ≠ hashes 0 1 ∧
      ValidOpSeq 2 ops ∧
      ¬ NoFalseNegatives ops
        (execOps (w := 64) 61 (by omega : 0 < 7) (by omega : 0 < 11) (by omega : 0 < 61)
          hashes ops).2 := by
  let hashes : Fin 1 → Fin 2 → ℕ := fun _ u ↦ if u.val = 0 then 5 else 5 + 7 * 11 * 61
  let ops : List (Op 2) := [.insert 0, .insert 1, .delete 1, .query 0]
  have hX : 0 < 7 := by omega
  have hY : 0 < 11 := by omega
  have hβ : 0 < 61 := by omega
  have hβw : 61 ≤ 64 := by omega
  refine ⟨hashes, ops, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · simp only [ops, ValidOpSeq, validOpSeqFrom_cons, ValidOp, stepSet_insert, stepSet_delete,
      stepSet_query, validOpSeqFrom_nil, Finset.notMem_empty, not_false_eq_true,
      Finset.card_empty, Nat.zero_lt_two, Finset.mem_insert, true_or, and_self, and_true]
    decide
  · intro hnoFN
    have hq : ops[3]? = some (.query 0) := rfl
    have hmem : (0 : Fin 2) ∈ activeSetBefore ops 3 := by
      simp [ops, activeSetBefore, activeSet, activeSetFrom, stepSet]
    have hres := hnoFN 3 (by decide) 0 hq hmem
    have haddr :
        hashAddress 7 11 61 hX hY hβ (hashes 0 1) =
          hashAddress 7 11 61 hX hY hβ (hashes 0 0) := by
      rw [hashAddress_eq_iff]
      simp [hashes]
    have hfalse :
        (execOps (X := 7) (Y := 11) (w := 64) 61 hX hY hβ hashes ops).2[3]? =
          some ⟨.query 0, false⟩ := by
      simp only [ops, execOps_eq_execOpsFrom, execOpsFrom_cons, stepOp_insert, stepOp_delete,
        stepOp_query, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
      rw [Bool.eq_false_iff]
      intro htrue
      rw [lookupKey_eq_true_iff _ hX hY hβ hβw hashes 0] at htrue
      have h0 := htrue 0
      rw [bitAt_deleteKey_eq_true_iff _ hX hY hβ hβw hashes 1] at h0
      exact h0.2 0 haddr
    rw [hfalse] at hres
    simp at hres

end TwoDBloomFilter

/-! ## Section 3.1 Test Cases (`def6`–`def9`, `main.tex:183-197`) -/

/-- Definition 1 (`def6`, `main.tex:183-185`): query set `Q` is a **Same Set** for inserted set `S`
when `Q = S`. -/
def IsSameSet {α : Type*} (S Q : Finset α) : Prop :=
  Q = S

/-- Semantic characterization of `IsSameSet`. -/
theorem isSameSet_iff {α : Type*} (S Q : Finset α) : IsSameSet S Q ↔ Q = S :=
  Iff.rfl

/-- Definition 2 (`def7`, `main.tex:187-189`): query set `Q` is a **Mixed Set** for inserted set
`S` when `Q = Q₁ ∪ Q₂` for nonempty `Q₁ ⊆ S` and nonempty `Q₂` disjoint from `S`. -/
def IsMixedSet {α : Type*} [DecidableEq α] (S Q : Finset α) : Prop :=
  ∃ Q₁ Q₂ : Finset α,
    Q₁.Nonempty ∧ Q₂.Nonempty ∧ Q = Q₁ ∪ Q₂ ∧ Q₁ ⊆ S ∧ Disjoint Q₂ S

/-- Semantic characterization of `IsMixedSet`. -/
theorem isMixedSet_iff {α : Type*} [DecidableEq α] (S Q : Finset α) :
    IsMixedSet S Q ↔
      ∃ Q₁ Q₂ : Finset α,
        Q₁.Nonempty ∧ Q₂.Nonempty ∧ Q = Q₁ ∪ Q₂ ∧ Q₁ ⊆ S ∧ Disjoint Q₂ S :=
  Iff.rfl

/-- Definition 3 (`def8`, `main.tex:191-193`; note the prose label swap with `def9` relative to
`main.tex:182`): query set `Q` is a **Disjoint Set** for inserted set `S` when `Q ∩ S = ∅`. -/
def IsDisjointSet {α : Type*} (S Q : Finset α) : Prop :=
  Disjoint Q S

/-- Semantic characterization of `IsDisjointSet`. -/
theorem isDisjointSet_iff {α : Type*} (S Q : Finset α) : IsDisjointSet S Q ↔ Disjoint Q S :=
  Iff.rfl

/-- Definition 4 (`def9`, `main.tex:195-197`): a **Random Set** query generator over universe `α`
is a probability distribution `PMF (Finset α)` over finite query sets. -/
abbrev RandomQueryDist (α : Type*) : Type _ :=
  PMF (Finset α)

/-- A Mixed Set is strictly neither a Same Set nor a Disjoint Set. -/
theorem isMixedSet_not_same_and_not_disjoint {α : Type*} [DecidableEq α]
    {S Q : Finset α} (h : IsMixedSet S Q) :
    ¬ IsSameSet S Q ∧ ¬ IsDisjointSet S Q := by
  rcases h with ⟨Q₁, Q₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, rfl, hsub, hdisj⟩
  constructor
  · intro hsame
    have hmem : x₂ ∈ S := by
      rw [← hsame]
      exact Finset.mem_union_right Q₁ hx₂
    exact Finset.disjoint_left.mp hdisj hx₂ hmem
  · intro hdisjQ
    have hmemQ : x₁ ∈ Q₁ ∪ Q₂ := Finset.mem_union_left Q₂ hx₁
    exact Finset.disjoint_left.mp hdisjQ hmemQ (hsub hx₁)

/-! ## Classification Counts, FPP, and Accuracy (`main.tex:374, 556, 579`) -/

/-- Number of true positives (`mem x = true` and `x ∈ S`) on query set `Q`. -/
def truePositives {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) : ℕ :=
  (Q.filter (fun x ↦ mem x = true ∧ x ∈ S)).card

/-- Number of false positives (`mem x = true` and `x ∉ S`) on query set `Q`. -/
def falsePositives {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) : ℕ :=
  (Q.filter (fun x ↦ mem x = true ∧ x ∉ S)).card

/-- Number of false negatives (`mem x = false` and `x ∈ S`) on query set `Q`. -/
def falseNegatives {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) : ℕ :=
  (Q.filter (fun x ↦ mem x = false ∧ x ∈ S)).card

/-- Number of true negatives (`mem x = false` and `x ∉ S`) on query set `Q`. -/
def trueNegatives {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) : ℕ :=
  (Q.filter (fun x ↦ mem x = false ∧ x ∉ S)).card

/-- Empirical false positive rate on query set `Q`: `FP / |Q|`. -/
noncomputable def queryFPP {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) : ℝ :=
  (falsePositives S Q mem : ℝ) / (Q.card : ℝ)

/-- Empirical accuracy on query set `Q`: `(TP + TN) / |Q|` (`main.tex:374`). -/
noncomputable def queryAccuracy {α : Type*} [DecidableEq α] (S Q : Finset α)
    (mem : α → Bool) : ℝ :=
  ((truePositives S Q mem + trueNegatives S Q mem : ℕ) : ℝ) / (Q.card : ℝ)

/-- The four classification counts partition the query set `Q`. -/
theorem tp_add_fp_add_fn_add_tn {α : Type*} [DecidableEq α] (S Q : Finset α) (mem : α → Bool) :
    truePositives S Q mem + falsePositives S Q mem +
      falseNegatives S Q mem + trueNegatives S Q mem = Q.card := by
  have hpart : ∀ (A : Finset α) (p : α → Prop) [DecidablePred p],
      (A.filter p).card + (A.filter (fun x ↦ ¬ p x)).card = A.card := by
    intro A p _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not A A p),
      Finset.filter_union_filter_not_eq]
  have hpos :
      (Q.filter (fun x ↦ mem x = true ∧ x ∈ S)).card +
        (Q.filter (fun x ↦ mem x = true ∧ x ∉ S)).card =
        (Q.filter (fun x ↦ mem x = true)).card := by
    simpa [Finset.filter_filter] using hpart (Q.filter (fun x ↦ mem x = true)) (fun x ↦ x ∈ S)
  have hneg :
      (Q.filter (fun x ↦ mem x = false ∧ x ∈ S)).card +
        (Q.filter (fun x ↦ mem x = false ∧ x ∉ S)).card =
        (Q.filter (fun x ↦ mem x = false)).card := by
    simpa [Finset.filter_filter] using hpart (Q.filter (fun x ↦ mem x = false)) (fun x ↦ x ∈ S)
  have hall :
      (Q.filter (fun x ↦ mem x = true)).card + (Q.filter (fun x ↦ mem x = false)).card =
        Q.card := by
    simpa [Bool.not_eq_true] using hpart Q (fun x ↦ mem x = true)
  unfold truePositives falsePositives falseNegatives trueNegatives
  omega

/-- **Accuracy-FPP identity (`main.tex:374`)**: whenever there are no false negatives on a
nonempty query set `Q`, accuracy satisfies `A = 1 - FPP`. -/
theorem queryAccuracy_eq_one_sub_queryFPP {α : Type*} [DecidableEq α]
    {S Q : Finset α} {mem : α → Bool}
    (hQ : Q.Nonempty) (hfn : falseNegatives S Q mem = 0) :
    queryAccuracy S Q mem = 1 - queryFPP S Q mem := by
  have hsum := tp_add_fp_add_fn_add_tn S Q mem
  rw [hfn] at hsum
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have hcard_ne : (Q.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hnat : truePositives S Q mem + trueNegatives S Q mem + falsePositives S Q mem = Q.card := by
    omega
  have hreal :
      ((truePositives S Q mem + trueNegatives S Q mem : ℕ) : ℝ) +
        (falsePositives S Q mem : ℝ) = (Q.card : ℝ) := by
    exact_mod_cast hnat
  unfold queryAccuracy queryFPP
  field_simp [hcard_ne]
  linarith

/-- Insert-only 2DBF has zero false negatives on every query set `Q` (`main.tex:374`). -/
theorem falseNegatives_insertList_eq_zero {α : Type*} [DecidableEq α] {X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) (Q : Finset α) :
    falseNegatives xs.toFinset Q
      (((TwoDBloomFilter.empty X Y w).insertList β hX hY hβ hashes xs).lookupKey
        β hX hY hβ hashes) = 0 := by
  unfold falseNegatives
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _hx ⟨hfalse, hmem⟩
  have htrue := TwoDBloomFilter.insertList_empty_zero_false_negatives
    hX hY hβ hβw hashes xs (List.mem_toFinset.mp hmem)
  rw [htrue] at hfalse
  cases hfalse

/-- For any insert-only 2DBF and nonempty query set `Q`, `queryAccuracy = 1 - queryFPP`
(`main.tex:374`). -/
theorem queryAccuracy_insertList_eq_one_sub_fpp {α : Type*} [DecidableEq α] {X Y w β k : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) {Q : Finset α} (hQ : Q.Nonempty) :
    let B := (TwoDBloomFilter.empty X Y w).insertList β hX hY hβ hashes xs
    queryAccuracy xs.toFinset Q (B.lookupKey β hX hY hβ hashes) =
      1 - queryFPP xs.toFinset Q (B.lookupKey β hX hY hβ hashes) :=
  queryAccuracy_eq_one_sub_queryFPP hQ
    (falseNegatives_insertList_eq_zero hX hY hβ hβw hashes xs Q)

/-- **Same Set has zero false positives (`main.tex:556`)**: when `Q = S`, `FP = 0` for any
membership function. -/
theorem falsePositives_eq_zero_of_isSameSet {α : Type*} [DecidableEq α]
    {S Q : Finset α} (hsame : IsSameSet S Q) (mem : α → Bool) :
    falsePositives S Q mem = 0 := by
  rw [isSameSet_iff] at hsame
  subst hsame
  unfold falsePositives
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨_, hnot⟩
  exact hnot hx

/-- **Same Set has zero false-positive rate (`main.tex:556`)**. -/
theorem queryFPP_eq_zero_of_isSameSet {α : Type*} [DecidableEq α]
    {S Q : Finset α} (hsame : IsSameSet S Q) (mem : α → Bool) :
    queryFPP S Q mem = 0 := by
  unfold queryFPP
  rw [falsePositives_eq_zero_of_isSameSet hsame mem]
  simp

/-- **Same Set has 100% accuracy for insert-only 2DBF (`main.tex:579`)**. -/
theorem queryAccuracy_insertList_eq_one_of_isSameSet {α : Type*} [DecidableEq α]
    {X Y w β k : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (xs : List α) {Q : Finset α}
    (hQ : Q.Nonempty) (hsame : IsSameSet xs.toFinset Q) :
    let B := (TwoDBloomFilter.empty X Y w).insertList β hX hY hβ hashes xs
    queryAccuracy xs.toFinset Q (B.lookupKey β hX hY hβ hashes) = 1 := by
  dsimp only
  rw [queryAccuracy_insertList_eq_one_sub_fpp hX hY hβ hβw hashes xs hQ,
    queryFPP_eq_zero_of_isSameSet hsame, sub_zero]

/-- On any Disjoint Set (`IsDisjointSet S Q`), both `TP` and `FN` are zero, so
`queryAccuracy = 1 - queryFPP` holds unconditionally for any membership filter. -/
theorem falseNegatives_eq_zero_of_isDisjointSet {α : Type*} [DecidableEq α]
    {S Q : Finset α} (hdisj : IsDisjointSet S Q) (mem : α → Bool) :
    falseNegatives S Q mem = 0 := by
  unfold falseNegatives
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨_, hmemS⟩
  exact Finset.disjoint_left.mp hdisj hx hmemS

end Papers.arxiv_2106_04365

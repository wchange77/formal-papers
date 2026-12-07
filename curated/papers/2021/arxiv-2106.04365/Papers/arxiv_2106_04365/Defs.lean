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

import Mathlib.Tactic.SplitIfs

/-!
# RobustBF: Core 2D Bloom Filter Definitions and Cell-Level Semantics

Core carrier and bit-level operations for the two-dimensional Bloom filter (`2DBF` / `robustBF`)
from Section 2.2 (Equations (1)–(3), `main.tex:137-160`) of Sabuzima Nayak and Ripon Patgiri,
*RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter* (`arXiv:2106.04365`), together
with exact cell-level bit semantics and execution over
`Cslib.DataStructure.ApproximateMembership.Op`.

## Main definitions

* `Papers.arxiv_2106_04365.bitMask`, `cellInsert`, `cellDelete`, `cellLookupBit`, `cellLookup`:
  cell-level bitmask `1 ≪ ρ`, OR insertion (Eq. 1), conditional XOR deletion (Eq. 2), and
  masked shift lookup (Eq. 3) on `BitVec w`.
* `Papers.arxiv_2106_04365.TwoDBloomFilter`: the `X × Y` grid of `w`-bit cells (`BitVec w`),
  with `empty`, `bitAt`, `hashAddress`, single-hash `insertHash`/`deleteHash`/`lookupHash`,
  multi-hash `insertKey`/`deleteKey`/`lookupKey`, `insertList`, and `execOps`.
* `Papers.arxiv_2106_04365.TwoDBloomFilter.IsInsertQueryOnly`: predicate restricting an
  operation list to insertions and queries (excluding deletions).

## Main results

* `Papers.arxiv_2106_04365.cellInsert_getLsbD`, `cellDelete_getLsbD`, `cellLookupBit_eq`,
  `cellLookup_eq_getLsbD`: exact bit-level semantics of Equations (1), (2), and (3).
* `Papers.arxiv_2106_04365.TwoDBloomFilter.bitAt_insertHash`, `bitAt_deleteHash`,
  `lookupHash_eq_bitAt`, `lookupKey_eq_true_iff`: abstraction-preserving bit-level interface
  for downstream proofs.
-/

public section

namespace Papers.arxiv_2106_04365

open Cslib.DataStructure.ApproximateMembership

/-! ## Cell-Level Bitwise Operations (Section 2.2, Equations (1)–(3)) -/

/-- Bitmask `(1 ≪ ρ)` in a `w`-bit cell (`main.tex:149`). -/
def bitMask (w ρ : ℕ) : BitVec w :=
  (1#w) <<< ρ

/-- Cell-level insertion (`main.tex:146-148`, Equation (1)):
`B_{i,j} ← B_{i,j} OR P`, where `P = 1 ≪ ρ`. -/
def cellInsert {w : ℕ} (cell : BitVec w) (ρ : ℕ) : BitVec w :=
  cell ||| bitMask w ρ

/-- Cell-level XOR deletion (`main.tex:152-154`, Equation (2)):
`B_{i,j} ← ((B_{i,j} AND P) == P ? (B_{i,j} ⊕ P) : B_{i,j})`. -/
def cellDelete {w : ℕ} (cell : BitVec w) (ρ : ℕ) : BitVec w :=
  let p := bitMask w ρ
  if (cell &&& p) == p then cell ^^^ p else cell

/-- Cell-level lookup bit word (`main.tex:157-159`, Equation (3)):
`F_{2DBF} ← (B_{i,j} AND P) ≫ ρ`. -/
def cellLookupBit {w : ℕ} (cell : BitVec w) (ρ : ℕ) : BitVec w :=
  (cell &&& bitMask w ρ) >>> ρ

/-- Boolean membership decision from Equation (3) (`main.tex:160`): returns `true` iff
`F_{2DBF} = 1`. -/
def cellLookup {w : ℕ} (cell : BitVec w) (ρ : ℕ) : Bool :=
  cellLookupBit cell ρ == 1#w

/-- Exact bit value of `bitMask w ρ` at index `b`. -/
theorem bitMask_getLsbD {w ρ b : ℕ} (hb : b < w) :
    (bitMask w ρ).getLsbD b = decide (b = ρ) := by
  simp only [bitMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hEq : b = ρ
  · subst hEq
    have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
    simp [hb, hw]
  · have hlt : b - ρ < w := Nat.lt_of_le_of_lt (Nat.sub_le b ρ) hb
    by_cases hlt' : b < ρ
    · simp [hlt', hEq]
    · have hsub : b - ρ ≠ 0 := by omega
      have htest : Nat.testBit 1 (b - ρ) = false := by
        cases h : b - ρ with
        | zero => exact absurd h hsub
        | succ m => simp [Nat.testBit_succ]
      simp [hlt', hlt, htest, hEq]

/-- Exact bit-level semantics of Equation (1) (`cellInsert`): sets bit `ρ` to `true` and preserves
all other bits (`main.tex:146-148`). -/
theorem cellInsert_getLsbD {w ρ b : ℕ} (cell : BitVec w) (hb : b < w) :
    (cellInsert cell ρ).getLsbD b = (cell.getLsbD b || decide (b = ρ)) := by
  simp [cellInsert, bitMask_getLsbD hb]

/-- The mask test `(cell &&& bitMask w ρ) == bitMask w ρ` in Equation (2) holds iff bit `ρ` of
`cell` is `true` (when `ρ < w`). -/
theorem cell_and_bitMask_beq_iff {w ρ : ℕ} (cell : BitVec w) (hρ : ρ < w) :
    ((cell &&& bitMask w ρ) == bitMask w ρ) = cell.getLsbD ρ := by
  cases hbit : cell.getLsbD ρ
  · rw [beq_eq_false_iff_ne]
    intro heq
    have hget := congrArg (fun v : BitVec w ↦ v.getLsbD ρ) heq
    simp [bitMask_getLsbD hρ, hbit] at hget
  · rw [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.getLsbD_and, bitMask_getLsbD hb]
    by_cases hEq : b = ρ
    · subst hEq
      simp [hbit]
    · simp [hEq]

/-- Exact bit-level semantics of Equation (2) (`cellDelete`): clears bit `ρ` to `false` and
preserves all other bits (`main.tex:152-154`). -/
theorem cellDelete_getLsbD {w ρ b : ℕ} (cell : BitVec w) (hρ : ρ < w) (hb : b < w) :
    (cellDelete cell ρ).getLsbD b = (cell.getLsbD b && !decide (b = ρ)) := by
  simp only [cellDelete, cell_and_bitMask_beq_iff cell hρ]
  cases hbit : cell.getLsbD ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hEq : b = ρ
    · subst hEq
      simp [hbit]
    · simp [hEq]
  · simp only [↓reduceIte, BitVec.getLsbD_xor, bitMask_getLsbD hb]
    by_cases hEq : b = ρ
    · subst hEq
      simp [hbit]
    · simp [hEq]

/-- Equation (2) (`cellDelete`) is algebraically equivalent to bit-clearing
`cell &&& ~~~bitMask w ρ`. -/
theorem cellDelete_eq_and_not_bitMask {w ρ : ℕ} (cell : BitVec w) (hρ : ρ < w) :
    cellDelete cell ρ = cell &&& ~~~(bitMask w ρ) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [cellDelete_getLsbD cell hρ hb, BitVec.getLsbD_and, BitVec.getLsbD_not, bitMask_getLsbD hb]
  simp [hb]

/-- Equation (3) (`cellLookupBit`) evaluates strictly to `1#w` if bit `ρ` is set and `0#w`
otherwise (`main.tex:157-160`). -/
theorem cellLookupBit_eq {w ρ : ℕ} (cell : BitVec w) (hρ : ρ < w) :
    cellLookupBit cell ρ = if cell.getLsbD ρ then 1#w else 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [cellLookupBit, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases hb0 : b = 0
  · subst hb0
    rw [Nat.add_zero, bitMask_getLsbD hρ]
    cases hbit : cell.getLsbD ρ <;> simp [hb]
  · have hright : (bitMask w ρ).getLsbD (ρ + b) = false := by
      by_cases hlt : ρ + b < w
      · rw [bitMask_getLsbD hlt]
        exact decide_eq_false (by omega)
      · exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt)
    rw [hright, Bool.and_false]
    cases hbit : cell.getLsbD ρ <;> simp [hb0]

/-- Equation (3) (`cellLookup`) returns `true` iff bit `ρ` of `cell` is `true` (`main.tex:160`). -/
theorem cellLookup_eq_getLsbD {w ρ : ℕ} (cell : BitVec w) (hρ : ρ < w) :
    cellLookup cell ρ = cell.getLsbD ρ := by
  simp only [cellLookup, cellLookupBit_eq cell hρ]
  cases hbit : cell.getLsbD ρ
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg (fun v : BitVec w ↦ v.getLsbD 0) heq
    have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le ρ) hρ
    simp [hw] at h0
  · simp

/-! ## Two-Dimensional Bloom Filter (`2DBF` / `robustBF`) -/

/-- A two-dimensional Bloom filter (`2DBF` / `robustBF`, Section 2.2, `main.tex:137-160`)
consisting of an `X × Y` array of `w`-bit cells (`BitVec w`). -/
@[ext]
structure TwoDBloomFilter (X Y w : ℕ) where
  /-- The 2D cell array storing a `w`-bit word at coordinates `(i, j)`. -/
  cell : Fin X → Fin Y → BitVec w

namespace TwoDBloomFilter

/-- The empty `X × Y` 2D Bloom filter with all cells initialized to `0#w`. -/
def empty (X Y w : ℕ) : TwoDBloomFilter X Y w where
  cell := fun _ _ ↦ 0#w

@[simp]
theorem empty_cell (X Y w : ℕ) (i : Fin X) (j : Fin Y) :
    (empty X Y w).cell i j = 0#w := by
  rfl

instance (X Y w : ℕ) : Inhabited (TwoDBloomFilter X Y w) :=
  ⟨empty X Y w⟩

/-- Extract bit `ρ` of cell `(i, j)` in a 2D Bloom filter. -/
def bitAt {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) : Bool :=
  (B.cell i j).getLsbD ρ.val

/-- Semantic characterization of `bitAt` in terms of `cell`. -/
theorem bitAt_eq_getLsbD {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    B.bitAt i j ρ = (B.cell i j).getLsbD ρ.val := by
  rfl

@[simp]
theorem bitAt_empty {X Y w β : ℕ} (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (empty X Y w).bitAt i j ρ = false := by
  simp [bitAt]

/-- Map a hash value `h : ℕ` to cell coordinates and intra-cell bit offset
`(h % X, h % Y, h % β)` (`main.tex:149`). -/
def hashAddress (X Y β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) :
    Fin X × Fin Y × Fin β :=
  (⟨h % X, Nat.mod_lt h hX⟩, ⟨h % Y, Nat.mod_lt h hY⟩, ⟨h % β, Nat.mod_lt h hβ⟩)

@[simp]
theorem hashAddress_fst_val {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) :
    (hashAddress X Y β hX hY hβ h).1.val = h % X := by
  rfl

@[simp]
theorem hashAddress_snd_fst_val {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) :
    (hashAddress X Y β hX hY hβ h).2.1.val = h % Y := by
  rfl

@[simp]
theorem hashAddress_snd_snd_val {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) :
    (hashAddress X Y β hX hY hβ h).2.2.val = h % β := by
  rfl

/-- Characterization of equality for `hashAddress`. -/
theorem hashAddress_eq_iff {X Y β : ℕ} (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (h : ℕ) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    hashAddress X Y β hX hY hβ h = (i, j, ρ) ↔
      h % X = i.val ∧ h % Y = j.val ∧ h % β = ρ.val := by
  simp [hashAddress, Prod.mk.injEq, Fin.ext_iff]

/-- Single-hash insertion into a 2D Bloom filter via Equation (1) (`main.tex:146-149`). -/
def insertHash {X Y w : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) : TwoDBloomFilter X Y w where
  cell i j :=
    let addr := hashAddress X Y β hX hY hβ h
    if i = addr.1 ∧ j = addr.2.1 then
      cellInsert (B.cell i j) addr.2.2.val
    else
      B.cell i j

/-- Single-hash deletion from a 2D Bloom filter via Equation (2) (`main.tex:152-154`). -/
def deleteHash {X Y w : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) : TwoDBloomFilter X Y w where
  cell i j :=
    let addr := hashAddress X Y β hX hY hβ h
    if i = addr.1 ∧ j = addr.2.1 then
      cellDelete (B.cell i j) addr.2.2.val
    else
      B.cell i j

/-- Single-hash lookup bit word `F_{2DBF}` via Equation (3) (`main.tex:157-159`). -/
def lookupHashBit {X Y w : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) : BitVec w :=
  let addr := hashAddress X Y β hX hY hβ h
  cellLookupBit (B.cell addr.1 addr.2.1) addr.2.2.val

/-- Single-hash Boolean lookup decision (`main.tex:160`). -/
def lookupHash {X Y w : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) : Bool :=
  let addr := hashAddress X Y β hX hY hβ h
  cellLookup (B.cell addr.1 addr.2.1) addr.2.2.val

/-- Cell-level characterization of `insertHash`. -/
theorem insertHash_cell {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) (i : Fin X) (j : Fin Y) :
    (B.insertHash β hX hY hβ h).cell i j =
      let addr := hashAddress X Y β hX hY hβ h
      if i = addr.1 ∧ j = addr.2.1 then cellInsert (B.cell i j) addr.2.2.val else B.cell i j := by
  rfl

/-- Cell-level characterization of `deleteHash`. -/
theorem deleteHash_cell {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (h : ℕ) (i : Fin X) (j : Fin Y) :
    (B.deleteHash β hX hY hβ h).cell i j =
      let addr := hashAddress X Y β hX hY hβ h
      if i = addr.1 ∧ j = addr.2.1 then cellDelete (B.cell i j) addr.2.2.val else B.cell i j := by
  rfl

/-- Exact bit-level effect of single-hash insertion (`insertHash`) when `β ≤ w`. -/
theorem bitAt_insertHash {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.insertHash β hX hY hβ h).bitAt i j ρ =
      (B.bitAt i j ρ || decide ((i, j, ρ) = hashAddress X Y β hX hY hβ h)) := by
  simp only [bitAt, insertHash_cell]
  set addr := hashAddress X Y β hX hY hβ h
  by_cases hij : i = addr.1 ∧ j = addr.2.1
  · rcases hij with ⟨rfl, rfl⟩
    have hbw : ρ.val < w := Nat.lt_of_lt_of_le ρ.isLt hβw
    simp only [and_self, ↓reduceIte, cellInsert_getLsbD (B.cell _ _) hbw]
    have hEq : decide (ρ.val = addr.2.2.val) = decide ((addr.1, addr.2.1, ρ) = addr) := by
      rcases addr with ⟨a, b, c⟩
      simp [Fin.ext_iff]
    rw [hEq]
  · simp only [hij, ↓reduceIte]
    have hne : (i, j, ρ) ≠ addr := by
      intro heq
      apply hij
      exact ⟨congrArg Prod.fst heq, congrArg (fun t ↦ t.2.1) heq⟩
    simp [hne]

/-- Exact bit-level effect of single-hash XOR deletion (`deleteHash`) when `β ≤ w`. -/
theorem bitAt_deleteHash {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ)
    (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.deleteHash β hX hY hβ h).bitAt i j ρ =
      (B.bitAt i j ρ && !decide ((i, j, ρ) = hashAddress X Y β hX hY hβ h)) := by
  simp only [bitAt, deleteHash_cell]
  set addr := hashAddress X Y β hX hY hβ h
  by_cases hij : i = addr.1 ∧ j = addr.2.1
  · rcases hij with ⟨rfl, rfl⟩
    have hρw : addr.2.2.val < w := Nat.lt_of_lt_of_le addr.2.2.isLt hβw
    have hbw : ρ.val < w := Nat.lt_of_lt_of_le ρ.isLt hβw
    simp only [and_self, ↓reduceIte, cellDelete_getLsbD (B.cell _ _) hρw hbw]
    have hEq : decide (ρ.val = addr.2.2.val) = decide ((addr.1, addr.2.1, ρ) = addr) := by
      rcases addr with ⟨a, b, c⟩
      simp [Fin.ext_iff]
    rw [hEq]
  · simp only [hij, ↓reduceIte]
    have hne : (i, j, ρ) ≠ addr := by
      intro heq
      apply hij
      exact ⟨congrArg Prod.fst heq, congrArg (fun t ↦ t.2.1) heq⟩
    simp [hne]

/-- Equation (3) lookup word equals `1#w` iff the addressed bit is `true`, and `0#w` otherwise. -/
theorem lookupHashBit_eq {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ) :
    let addr := hashAddress X Y β hX hY hβ h
    B.lookupHashBit β hX hY hβ h = if B.bitAt addr.1 addr.2.1 addr.2.2 then 1#w else 0#w := by
  dsimp only [lookupHashBit, bitAt]
  exact cellLookupBit_eq _ (Nat.lt_of_lt_of_le (hashAddress X Y β hX hY hβ h).2.2.isLt hβw)

/-- Single-hash Boolean lookup equals the addressed bit of `B` when `β ≤ w`. -/
theorem lookupHash_eq_bitAt {X Y w β : ℕ} (B : TwoDBloomFilter X Y w)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w) (h : ℕ) :
    let addr := hashAddress X Y β hX hY hβ h
    B.lookupHash β hX hY hβ h = B.bitAt addr.1 addr.2.1 addr.2.2 := by
  dsimp only [lookupHash, bitAt]
  exact cellLookup_eq_getLsbD _ (Nat.lt_of_lt_of_le (hashAddress X Y β hX hY hβ h).2.2.isLt hβw)

/-- Multi-hash insertion of an item `x` using `k` hash functions `hashes : Fin k → α → ℕ`
(`main.tex:145-149`). -/
def insertKey {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) (x : α) :
    TwoDBloomFilter X Y w :=
  (List.finRange k).foldl (fun acc r ↦ acc.insertHash β hX hY hβ (hashes r x)) B

/-- Multi-hash deletion of an item `x` using `k` hash functions (`main.tex:151-154`). -/
def deleteKey {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) (x : α) :
    TwoDBloomFilter X Y w :=
  (List.finRange k).foldl (fun acc r ↦ acc.deleteHash β hX hY hβ (hashes r x)) B

/-- Multi-hash lookup of an item `x` using `k` hash functions (`main.tex:156-160`):
returns `true` iff every hash position reports `1`. -/
def lookupKey {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) (x : α) : Bool :=
  (List.finRange k).all (fun r ↦ B.lookupHash β hX hY hβ (hashes r x))

/-- Exact bit-level characterization of `insertKey` across any `k` hash functions. -/
theorem bitAt_insertKey_eq_true_iff {α : Type*} {X Y w β k : ℕ}
    (B : TwoDBloomFilter X Y w) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.insertKey β hX hY hβ hashes x).bitAt i j ρ = true ↔
      B.bitAt i j ρ = true ∨
        ∃ r : Fin k, hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ) := by
  have hfold : ∀ (rs : List (Fin k)) (acc : TwoDBloomFilter X Y w),
      (rs.foldl (fun a r ↦ a.insertHash β hX hY hβ (hashes r x)) acc).bitAt i j ρ = true ↔
        acc.bitAt i j ρ = true ∨
          ∃ r ∈ rs, hashAddress X Y β hX hY hβ (hashes r x) = (i, j, ρ) := by
    intro rs
    induction rs with
    | nil =>
      intro acc
      simp
    | cons r rest ih =>
      intro acc
      rw [List.foldl_cons, ih, bitAt_insertHash acc hX hY hβ hβw (hashes r x) i j ρ]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((hacc | hEq) | ⟨r', hr', haddr⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨r, Or.inl rfl, hEq.symm⟩
        · exact Or.inr ⟨r', Or.inr hr', haddr⟩
      · rintro (hacc | ⟨r', rfl | hr', haddr⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr haddr.symm)
        · exact Or.inr ⟨r', hr', haddr⟩
  simpa [insertKey] using hfold (List.finRange k) B

/-- Exact bit-level characterization of `deleteKey` across any `k` hash functions. -/
theorem bitAt_deleteKey_eq_true_iff {α : Type*} {X Y w β k : ℕ}
    (B : TwoDBloomFilter X Y w) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) (i : Fin X) (j : Fin Y) (ρ : Fin β) :
    (B.deleteKey β hX hY hβ hashes x).bitAt i j ρ = true ↔
      B.bitAt i j ρ = true ∧
        ∀ r : Fin k, hashAddress X Y β hX hY hβ (hashes r x) ≠ (i, j, ρ) := by
  have hfold : ∀ (rs : List (Fin k)) (acc : TwoDBloomFilter X Y w),
      (rs.foldl (fun a r ↦ a.deleteHash β hX hY hβ (hashes r x)) acc).bitAt i j ρ = true ↔
        acc.bitAt i j ρ = true ∧
          ∀ r ∈ rs, hashAddress X Y β hX hY hβ (hashes r x) ≠ (i, j, ρ) := by
    intro rs
    induction rs with
    | nil =>
      intro acc
      simp
    | cons r rest ih =>
      intro acc
      rw [List.foldl_cons, ih, bitAt_deleteHash acc hX hY hβ hβw (hashes r x) i j ρ]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons]
      constructor
      · rintro ⟨⟨hacc, hne⟩, hrest⟩
        refine ⟨hacc, ?_⟩
        rintro r' (rfl | hr')
        · exact Ne.symm hne
        · exact hrest r' hr'
      · rintro ⟨hacc, hall⟩
        exact ⟨⟨hacc, Ne.symm (hall r (Or.inl rfl))⟩, fun r' hr' ↦ hall r' (Or.inr hr')⟩
  simpa [deleteKey] using hfold (List.finRange k) B

/-- `lookupKey` returns `true` iff every hash position `r : Fin k` has its bit set. -/
theorem lookupKey_eq_true_iff {α : Type*} {X Y w β k : ℕ}
    (B : TwoDBloomFilter X Y w) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hβw : β ≤ w)
    (hashes : Fin k → α → ℕ) (x : α) :
    B.lookupKey β hX hY hβ hashes x = true ↔
      ∀ r : Fin k,
        let addr := hashAddress X Y β hX hY hβ (hashes r x)
        B.bitAt addr.1 addr.2.1 addr.2.2 = true := by
  simp only [lookupKey, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h r
    simpa [lookupHash_eq_bitAt B hX hY hβ hβw (hashes r x)] using h r
  · intro h r
    simpa [lookupHash_eq_bitAt B hX hY hβ hβw (hashes r x)] using h r

/-- Insert a list of keys sequentially into a 2D Bloom filter. -/
def insertList {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) (xs : List α) :
    TwoDBloomFilter X Y w :=
  xs.foldl (fun acc x ↦ acc.insertKey β hX hY hβ hashes x) B

@[simp]
theorem insertList_nil {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) :
    B.insertList β hX hY hβ hashes [] = B := by
  rfl

@[simp]
theorem insertList_cons {α : Type*} {X Y w k : ℕ} (B : TwoDBloomFilter X Y w) (β : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β) (hashes : Fin k → α → ℕ) (x : α) (xs : List α) :
    B.insertList β hX hY hβ hashes (x :: xs) =
      (B.insertKey β hX hY hβ hashes x).insertList β hX hY hβ hashes xs := by
  rfl

/-- Single-step execution of a `Cslib.DataStructure.ApproximateMembership.Op` on a
2D Bloom filter. -/
def stepOp {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) :
    (o : Op U) → TwoDBloomFilter X Y w × Result o
  | .insert u => (B.insertKey β hX hY hβ hashes u, PUnit.unit)
  | .delete u => (B.deleteKey β hX hY hβ hashes u, PUnit.unit)
  | .query u => (B, B.lookupKey β hX hY hβ hashes u)

@[simp]
theorem stepOp_insert {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) (u : Fin U) :
    stepOp β hX hY hβ hashes B (.insert u) =
      (B.insertKey β hX hY hβ hashes u, PUnit.unit) := by
  rfl

@[simp]
theorem stepOp_delete {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) (u : Fin U) :
    stepOp β hX hY hβ hashes B (.delete u) =
      (B.deleteKey β hX hY hβ hashes u, PUnit.unit) := by
  rfl

@[simp]
theorem stepOp_query {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) (u : Fin U) :
    stepOp β hX hY hβ hashes B (.query u) =
      (B, B.lookupKey β hX hY hβ hashes u) := by
  rfl

/-- Execute a list of approximate-membership operations from initial filter state `B`,
returning the final state and the aligned transcript `List (Label U)`. -/
def execOpsFrom {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) :
    TwoDBloomFilter X Y w → List (Op U) → TwoDBloomFilter X Y w × List (Label U)
  | B, [] => (B, [])
  | B, o :: rest =>
    let step := stepOp β hX hY hβ hashes B o
    let tail := execOpsFrom β hX hY hβ hashes step.1 rest
    (tail.1, ⟨o, step.2⟩ :: tail.2)

@[simp]
theorem execOpsFrom_nil {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) :
    execOpsFrom β hX hY hβ hashes B [] = (B, []) := by
  rfl

@[simp]
theorem execOpsFrom_cons {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (B : TwoDBloomFilter X Y w) (o : Op U) (rest : List (Op U)) :
    execOpsFrom β hX hY hβ hashes B (o :: rest) =
      let step := stepOp β hX hY hβ hashes B o
      let tail := execOpsFrom β hX hY hβ hashes step.1 rest
      (tail.1, ⟨o, step.2⟩ :: tail.2) := by
  rfl

/-- Execute a list of operations starting from the empty 2D Bloom filter. -/
def execOps {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (ops : List (Op U)) :
    TwoDBloomFilter X Y w × List (Label U) :=
  execOpsFrom β hX hY hβ hashes (empty X Y w) ops

theorem execOps_eq_execOpsFrom {U X Y w k : ℕ} (β : ℕ) (hX : 0 < X) (hY : 0 < Y) (hβ : 0 < β)
    (hashes : Fin k → Fin U → ℕ) (ops : List (Op U)) :
    execOps (w := w) β hX hY hβ hashes ops =
      execOpsFrom β hX hY hβ hashes (empty X Y w) ops := by
  rfl

/-- Predicate asserting an operation sequence performs only insertions and queries
(excluding deletions). -/
def IsInsertQueryOnly {U : ℕ} (ops : List (Op U)) : Prop :=
  ∀ o ∈ ops, ∀ u : Fin U, o ≠ .delete u

@[simp]
theorem isInsertQueryOnly_nil {U : ℕ} : IsInsertQueryOnly ([] : List (Op U)) := by
  intro o ho
  cases ho

theorem isInsertQueryOnly_cons {U : ℕ} {o : Op U} {rest : List (Op U)} :
    IsInsertQueryOnly (o :: rest) ↔
      (∀ u : Fin U, o ≠ .delete u) ∧ IsInsertQueryOnly rest := by
  constructor
  · intro h
    exact ⟨h o (List.mem_cons_self ..), fun o' ho' ↦ h o' (List.mem_cons_of_mem o ho')⟩
  · rintro ⟨ho, hrest⟩ o' ho'
    rcases List.mem_cons.mp ho' with rfl | hmem
    · exact ho
    · exact hrest o' hmem

end TwoDBloomFilter

end Papers.arxiv_2106_04365

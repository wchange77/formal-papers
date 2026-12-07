module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "countBF: A
   General-purpose High Accuracy and Space Efficient Counting Bloom Filter", arXiv:2106.04364,
   https://arxiv.org/abs/2106.04364. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.FinRange

/-!
# countBF: Bit-Packed Architecture and Core Algorithms

This module formalizes the 2-dimensional bit-packed counting Bloom filter `countBF` introduced by
Sabuzima Nayak and Ripon Patgiri, *"countBF: A General-purpose High Accuracy and Space Efficient
Counting Bloom Filter"* (`arXiv:2106.04364`, Section 2, `main.tex:57-187`, and Section 4.2,
`main.tex:1033-1038`).

## Main definitions

* `Papers.arxiv_2106_04364.extractMask`, `Papers.arxiv_2106_04364.resetMask`:
  the `l`-th counter extract mask `M^e_l` and reset mask `M^r_l` inside a `β`-bit word
  (`main.tex:68-71`).
* `Papers.arxiv_2106_04364.getCounter`, `Papers.arxiv_2106_04364.writeCounter`:
  bit-packed counter read and masked in-place write inside a single `β`-bit cell.
* `Papers.arxiv_2106_04364.CountBFLayout`, `Papers.arxiv_2106_04364.CountBF`:
  prime-dimensioned 2D bit-packed filter geometry and filter array `B_{x,y}` (`main.tex:65, 74`).
* `Papers.arxiv_2106_04364.CountBF.increment` (Algorithm 2, `main.tex:92-111`),
  `Papers.arxiv_2106_04364.CountBF.insert` (Algorithm 1, `main.tex:78-89`),
  `Papers.arxiv_2106_04364.CountBF.test` (Algorithm 4, `main.tex:130-146`),
  `Papers.arxiv_2106_04364.CountBF.lookup` (Algorithm 3, `main.tex:116-128`),
  `Papers.arxiv_2106_04364.CountBF.decrement` (repaired Algorithm 6, `main.tex:165-184`),
  `Papers.arxiv_2106_04364.CountBF.delete` (Algorithm 5, `main.tex:151-162`),
  `Papers.arxiv_2106_04364.CountBF.frequencyCount` (Equation `(1)`, `main.tex:1035-1037`).
* `Papers.arxiv_2106_04364.decrementCellLiteralInt`,
  `Papers.arxiv_2106_04364.decrementCellLiteralUnsigned`,
  `Papers.arxiv_2106_04364.getCounterProseShift`:
  literal transcriptions of source Algorithm 6 (`main.tex:173-177`) and prose shift formula
  (`main.tex:68`) used for formalization-note counterexamples.

## Main results

* `Papers.arxiv_2106_04364.getCounter_lt`,
  `Papers.arxiv_2106_04364.getCounter_writeCounter_same`,
  `Papers.arxiv_2106_04364.getCounter_writeCounter_ne`,
  `Papers.arxiv_2106_04364.getLsbD_writeCounter_unused`:
  exact bit-packing refinement and non-interference across counters in a cell.
* `Papers.arxiv_2106_04364.CountBF.readCounter_increment`,
  `Papers.arxiv_2106_04364.CountBF.readCounter_decrement`,
  `Papers.arxiv_2106_04364.CountBF.readCounter_insert`,
  `Papers.arxiv_2106_04364.CountBF.lookup_eq_true_iff`,
  `Papers.arxiv_2106_04364.CountBF.lookup_eq_true_iff_one_le_frequencyCount`:
  complete semantic specifications of Algorithms 1–6 and Equation `(1)`.
* Concrete 64-bit mask and bit-wastage identities matching `main.tex:68, 71, 236, 999`.
-/

public section

namespace Papers.arxiv_2106_04364

/-! ### Bit-level masks and single-cell counter packing -/

/-- Number of `α`-bit counters packed into one `β`-bit cell (`η = ⌊β / α⌋`, `main.tex:65, 74`). -/
@[expose] def countersPerCell (β α : ℕ) : ℕ := β / α

/-- Unused (wasted) bits remaining in each `β`-bit cell (`β mod α`, `main.tex:74, 999`). -/
@[expose] def wastedBitsPerCell (β α : ℕ) : ℕ := β % α

/-- The `l`-th extract mask `M^e_l` for `α`-bit counters inside a `β`-bit word (`main.tex:68`).
Bits in `[α * l, α * (l + 1))` are set to `1` and all other bits are `0`. -/
def extractMask (β α l : ℕ) : BitVec β :=
  BitVec.ofNat β ((2 ^ α - 1) * 2 ^ (α * l))

/-- The `l`-th reset mask `M^r_l` for `α`-bit counters inside a `β`-bit word (`main.tex:71`),
obtained as the bitwise complement of `extractMask β α l`. -/
def resetMask (β α l : ℕ) : BitVec β :=
  ~~~ extractMask β α l

/-- Extract the `l`-th `α`-bit counter from a `β`-bit cell via `(cell &&& M^e_l) >>> (α * l)`
(`main.tex:98-99, 136-137, 171-172`). -/
def getCounter (β α : ℕ) (cell : BitVec β) (l : ℕ) : ℕ :=
  ((cell &&& extractMask β α l) >>> (α * l)).toNat

/-- Prose extraction formula from `main.tex:68` using right-shift `η * l` instead of `α * l`. -/
def getCounterProseShift (β α : ℕ) (cell : BitVec β) (l : ℕ) : ℕ :=
  ((cell &&& extractMask β α l) >>> (countersPerCell β α * l)).toNat

/-- Write value `val` into the `l`-th `α`-bit counter of `cell` via masked clear-and-OR:
`(cell &&& M^r_l) ||| (val <<< (α * l))` (`main.tex:105-107, 178-180`). -/
def writeCounter (β α : ℕ) (cell : BitVec β) (l val : ℕ) : BitVec β :=
  (cell &&& resetMask β α l) ||| (BitVec.ofNat β val <<< (α * l))

/-- Bit-level characterization of `extractMask β α l` when slot `l` fits inside `β` bits. -/
theorem getLsbD_extractMask {β α l b : ℕ} (hfit : α * (l + 1) ≤ β) :
    (extractMask β α l).getLsbD b = decide (α * l ≤ b ∧ b < α * (l + 1)) := by
  have hmul : α * (l + 1) = α * l + α := Nat.mul_succ α l
  unfold extractMask
  rw [BitVec.getLsbD_ofNat, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hb : b < β
  · by_cases hge : α * l ≤ b
    · have hsub : (2 ^ α - 1).testBit (b - α * l) = decide (b - α * l < α) :=
        Nat.testBit_two_pow_sub_one α (b - α * l)
      simp only [hb, decide_true, Bool.true_and, ge_iff_le, hge, hsub]
      by_cases hlt : b < α * (l + 1)
      · have : b - α * l < α := by omega
        simp [hlt, this]
      · have : ¬ (b - α * l < α) := by omega
        simp [hlt, this]
    · simp [hb, hge]
  · have : ¬ (b < α * (l + 1)) := by omega
    simp [hb, this]

/-- Bit-level characterization of `resetMask β α l` when slot `l` fits inside `β` bits. -/
theorem getLsbD_resetMask {β α l b : ℕ} (hfit : α * (l + 1) ≤ β) :
    (resetMask β α l).getLsbD b =
      (decide (b < β) && !(decide (α * l ≤ b ∧ b < α * (l + 1)))) := by
  unfold resetMask
  rw [BitVec.getLsbD_not, getLsbD_extractMask hfit]

/-- Bit-level characterization of the shifted masked counter word. -/
private theorem getLsbD_extract_shift {β α l b : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) :
    ((cell &&& extractMask β α l) >>> (α * l)).getLsbD b =
      (decide (b < α) && cell.getLsbD (α * l + b)) := by
  have hmul : α * (l + 1) = α * l + α := Nat.mul_succ α l
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, getLsbD_extractMask hfit]
  by_cases hb : b < α
  · have hlo : α * l ≤ α * l + b := by omega
    have hhi : α * l + b < α * (l + 1) := by omega
    simp [hb, hlo, hhi]
  · have hhi : ¬ (α * l + b < α * (l + 1)) := by omega
    simp [hb, hhi]

/-- Every extracted `α`-bit counter value is strictly less than `2 ^ α`. -/
theorem getCounter_lt {β α l : ℕ} (cell : BitVec β) (hfit : α * (l + 1) ≤ β) :
    getCounter β α cell l < 2 ^ α := by
  unfold getCounter
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  rw [BitVec.testBit_toNat, getLsbD_extract_shift cell hfit]
  have : ¬ (b < α) := by omega
  simp [this]

/-- Extracting any counter from a zero-initialized cell yields `0`. -/
@[simp]
theorem getCounter_zero (β α l : ℕ) : getCounter β α (0#β) l = 0 := by
  unfold getCounter
  simp

/-- Bit-level characterization of `writeCounter β α cell l val` when `val < 2 ^ α`. -/
theorem getLsbD_writeCounter {β α l val b : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) (hval : val < 2 ^ α) :
    (writeCounter β α cell l val).getLsbD b =
      if α * l ≤ b ∧ b < α * (l + 1) then val.testBit (b - α * l)
      else cell.getLsbD b := by
  have hmul : α * (l + 1) = α * l + α := Nat.mul_succ α l
  unfold writeCounter
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_resetMask hfit,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  split_ifs with h
  · have hbβ : b < β := by omega
    have hsubβ : b - α * l < β := by omega
    simp [hbβ, hsubβ, h.1, h.2]
  · by_cases hbβ : b < β
    · by_cases hlo : α * l ≤ b
      · have hnotlt : ¬ (b < α * (l + 1)) := fun hlt ↦ h ⟨hlo, hlt⟩
        have hge : α ≤ b - α * l := by omega
        have htb : val.testBit (b - α * l) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) hge))
        simp [hbβ, hlo, hnotlt, htb]
      · simp [hbβ, hlo]
    · have hcell : cell.getLsbD b = false := BitVec.getLsbD_of_ge cell b (by omega)
      simp [hbβ, hcell]

/-- Reading back slot `l` after writing `val < 2 ^ α` to slot `l` recovers `val` exactly. -/
theorem getCounter_writeCounter_same {β α l val : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) (hval : val < 2 ^ α) :
    getCounter β α (writeCounter β α cell l val) l = val := by
  have hmul : α * (l + 1) = α * l + α := Nat.mul_succ α l
  apply Nat.eq_of_testBit_eq
  intro b
  unfold getCounter
  rw [BitVec.testBit_toNat, getLsbD_extract_shift _ hfit, getLsbD_writeCounter cell hfit hval]
  by_cases hb : b < α
  · have hlo : α * l ≤ α * l + b := by omega
    have hhi : α * l + b < α * (l + 1) := by omega
    simp [hb, hlo, hhi]
  · have htb : val.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hb, htb]

/-- Writing slot `l` leaves every other slot `l' ≠ l` in the same cell completely unchanged. -/
theorem getCounter_writeCounter_ne {β α l l' val : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) (hfit' : α * (l' + 1) ≤ β) (hval : val < 2 ^ α) (hne : l' ≠ l) :
    getCounter β α (writeCounter β α cell l val) l' = getCounter β α cell l' := by
  have hmul' : α * (l' + 1) = α * l' + α := Nat.mul_succ α l'
  apply Nat.eq_of_testBit_eq
  intro b
  unfold getCounter
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat,
    getLsbD_extract_shift _ hfit', getLsbD_extract_shift _ hfit',
    getLsbD_writeCounter cell hfit hval]
  by_cases hb : b < α
  · have hout : ¬ (α * l ≤ α * l' + b ∧ α * l' + b < α * (l + 1)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : l' + 1 ≤ l := hlt
        have hmul : α * (l' + 1) ≤ α * l := Nat.mul_le_mul_left α hle
        omega
      · have hle : l + 1 ≤ l' := hgt
        have hmul : α * (l + 1) ≤ α * l' := Nat.mul_le_mul_left α hle
        omega
    simp [hb, hout]
  · simp [hb]

/-- Writing any packed counter slot leaves all unused (wasted) high bits untouched. -/
theorem getLsbD_writeCounter_unused {β α l val b : ℕ} (cell : BitVec β)
    (hl : l < countersPerCell β α) (hval : val < 2 ^ α)
    (hb : α * countersPerCell β α ≤ b) :
    (writeCounter β α cell l val).getLsbD b = cell.getLsbD b := by
  have hfit : α * (l + 1) ≤ β := by
    calc
      α * (l + 1) ≤ α * (β / α) := Nat.mul_le_mul_left α hl
      _ ≤ β := Nat.mul_div_le β α
  rw [getLsbD_writeCounter cell hfit hval]
  have hout : ¬ (α * l ≤ b ∧ b < α * (l + 1)) := by
    have hle : α * (l + 1) ≤ α * countersPerCell β α := Nat.mul_le_mul_left α hl
    omega
  simp [hout]

/-- Exact bit partition of a cell into packed counter bits plus wasted remainder bits
(`main.tex:74, 999`). -/
theorem mul_countersPerCell_add_wastedBitsPerCell (β α : ℕ) :
    α * countersPerCell β α + wastedBitsPerCell β α = β :=
  Nat.div_add_mod β α

/-! ### Concrete 64-bit mask and bit-wastage verifications from `main.tex` -/

/-- Third 7-bit extract mask in a 64-bit cell (`l = 2`, 0-indexed) equals `0x00000000001FC000`
(`main.tex:68`). -/
theorem extractMask_64_7_2 : extractMask 64 7 2 = 0x00000000001FC000#64 := by
  unfold extractMask
  decide

/-- Third 7-bit reset mask in a 64-bit cell (`l = 2`, 0-indexed) equals `0xFFFFFFFFFFE03FFF`
(`main.tex:71`). -/
theorem resetMask_64_7_2 : resetMask 64 7 2 = 0xFFFFFFFFFFE03FFF#64 := by
  unfold resetMask extractMask
  decide

/-- Second 8-bit extract mask in a 64-bit cell (`l = 1`, 0-indexed) equals `0x000000000000FF00`
(`main.tex:68`). -/
theorem extractMask_64_8_1 : extractMask 64 8 1 = 0x000000000000FF00#64 := by
  unfold extractMask
  decide

/-- Second 8-bit reset mask in a 64-bit cell (`l = 1`, 0-indexed) equals `0xFFFFFFFFFFFF00FF`
(`main.tex:71`). -/
theorem resetMask_64_8_1 : resetMask 64 8 1 = 0xFFFFFFFFFFFF00FF#64 := by
  unfold resetMask extractMask
  decide

/-- Counter counts per 64-bit cell for 3-, 4-, 5-, 6-, 7-, and 8-bit counters are
21, 16, 12, 10, 9, and 8 respectively (`main.tex:236`). -/
theorem countersPerCell_64_table :
    countersPerCell 64 3 = 21 ∧ countersPerCell 64 4 = 16 ∧ countersPerCell 64 5 = 12 ∧
    countersPerCell 64 6 = 10 ∧ countersPerCell 64 7 = 9 ∧ countersPerCell 64 8 = 8 := by
  unfold countersPerCell
  omega

/-- Wasted (unused) bits per 64-bit cell for 3-, 4-, 5-, 6-, 7-, and 8-bit counters are
1, 0, 4, 4, 1, and 0 respectively (`main.tex:961-969, 999`, Figure `mem`). -/
theorem wastedBitsPerCell_64_table :
    wastedBitsPerCell 64 3 = 1 ∧ wastedBitsPerCell 64 4 = 0 ∧ wastedBitsPerCell 64 5 = 4 ∧
    wastedBitsPerCell 64 6 = 4 ∧ wastedBitsPerCell 64 7 = 1 ∧ wastedBitsPerCell 64 8 = 0 := by
  unfold wastedBitsPerCell
  omega

/-! ### Single-cell increment and decrement operations -/

/-- Single-cell saturating increment implementing lines 98–107 of Algorithm 2 (`main.tex:92-111`)
with overflow ceiling `MAX = 2 ^ α`: if `c + 1 = 2 ^ α`, counter overflow returns `cell`
unchanged; otherwise `c + 1` is written back into slot `l`. -/
def incrementCell (β α : ℕ) (cell : BitVec β) (l : ℕ) : BitVec β :=
  let c := getCounter β α cell l
  let c' := c + 1
  if c' = 2 ^ α then cell else writeCounter β α cell l c'

/-- When `α < β`, the natural-number overflow test `c + 1 = 2 ^ α` agrees with the `β`-bit word
comparison `BitVec.ofNat β c + 1 = BitVec.ofNat β (2 ^ α)`. -/
theorem incrementCell_overflow_iff_bitVec {β α c : ℕ} (hαβ : α < β) (hc : c < 2 ^ α) :
    (BitVec.ofNat β c + 1 = BitVec.ofNat β (2 ^ α)) ↔ c + 1 = 2 ^ α := by
  have hpow : 2 ^ α < 2 ^ β := Nat.pow_lt_pow_right (by omega) hαβ
  have h1lt : 1 < 2 ^ β := lt_of_le_of_lt (Nat.one_le_two_pow) hpow
  have h1 : (1 : BitVec β).toNat = 1 := by
    change (BitVec.ofNat β 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  have hcmod : c % 2 ^ β = c := Nat.mod_eq_of_lt (lt_trans hc hpow)
  have h2mod : 2 ^ α % 2 ^ β = 2 ^ α := Nat.mod_eq_of_lt hpow
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1, hcmod, h2mod] at hnat
    rwa [Nat.mod_eq_of_lt (by omega)] at hnat
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1, hcmod, h2mod, h]

/-- Repaired single-cell decrement corresponding to Algorithm 6 (`main.tex:165-184`): checks
`c < 1` (i.e. `c = 0`, equivalently `(c : ℤ) - 1 < 0`) before decrementing, preventing underflow
while allowing a unit counter `1` to decrement cleanly to `0`. -/
def decrementCell (β α : ℕ) (cell : BitVec β) (l : ℕ) : BitVec β :=
  let c := getCounter β α cell l
  if c < 1 then cell else writeCounter β α cell l (c - 1)

/-- Literal mathematical-integer transcription of Algorithm 6 (`main.tex:171-180`): computes
`c' = (c : ℤ) - 1` and returns unchanged whenever `c' < 1`. -/
def decrementCellLiteralInt (β α : ℕ) (cell : BitVec β) (l : ℕ) : BitVec β :=
  let c : ℤ := (getCounter β α cell l : ℤ) - 1
  if c < 1 then cell else writeCounter β α cell l c.toNat

/-- Literal unsigned `BitVec β` transcription of Algorithm 6 (`main.tex:171-180`): performs
`BitVec` subtraction `c - 1` before testing `c < 1`. -/
def decrementCellLiteralUnsigned (β α : ℕ) (cell : BitVec β) (l : ℕ) : BitVec β :=
  let c : BitVec β := ((cell &&& extractMask β α l) >>> (α * l)) - 1
  if c.toNat < 1 then cell else (cell &&& resetMask β α l) ||| (c <<< (α * l))

/-- Semantic specification of `incrementCell` on the addressed slot: saturates at `2 ^ α - 1`. -/
theorem getCounter_incrementCell_same {β α l : ℕ} (cell : BitVec β) (hfit : α * (l + 1) ≤ β) :
    getCounter β α (incrementCell β α cell l) l =
      min (getCounter β α cell l + 1) (2 ^ α - 1) := by
  have hlt : getCounter β α cell l < 2 ^ α := getCounter_lt cell hfit
  unfold incrementCell
  dsimp only
  split_ifs with h
  · omega
  · have hlt' : getCounter β α cell l + 1 < 2 ^ α := by omega
    rw [getCounter_writeCounter_same cell hfit hlt']
    omega

/-- `incrementCell` does not modify any other slot `l' ≠ l` in the cell. -/
theorem getCounter_incrementCell_ne {β α l l' : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) (hfit' : α * (l' + 1) ≤ β) (hne : l' ≠ l) :
    getCounter β α (incrementCell β α cell l) l' = getCounter β α cell l' := by
  have hlt : getCounter β α cell l < 2 ^ α := getCounter_lt cell hfit
  unfold incrementCell
  dsimp only
  split_ifs with h
  · rfl
  · exact getCounter_writeCounter_ne cell hfit hfit' (by omega) hne

/-- Semantic specification of repaired `decrementCell` on the addressed slot: subtracts `1`
(saturating at `0`). -/
theorem getCounter_decrementCell_same {β α l : ℕ} (cell : BitVec β) (hfit : α * (l + 1) ≤ β) :
    getCounter β α (decrementCell β α cell l) l = getCounter β α cell l - 1 := by
  have hlt : getCounter β α cell l < 2 ^ α := getCounter_lt cell hfit
  unfold decrementCell
  dsimp only
  split_ifs with h
  · omega
  · exact getCounter_writeCounter_same cell hfit (by omega)

/-- Repaired `decrementCell` does not modify any other slot `l' ≠ l` in the cell. -/
theorem getCounter_decrementCell_ne {β α l l' : ℕ} (cell : BitVec β)
    (hfit : α * (l + 1) ≤ β) (hfit' : α * (l' + 1) ≤ β) (hne : l' ≠ l) :
    getCounter β α (decrementCell β α cell l) l' = getCounter β α cell l' := by
  have hlt : getCounter β α cell l < 2 ^ α := getCounter_lt cell hfit
  unfold decrementCell
  dsimp only
  split_ifs with h
  · rfl
  · exact getCounter_writeCounter_ne cell hfit hfit' (by omega) hne

/-! ### Prime-dimensioned 2D `countBF` structure and Algorithms 1–6 -/

/-- Valid geometric and bit-packing parameters of a `countBF` filter (`main.tex:65, 74`):
cell bit-width `β = cellBits`, counter bit-width `α = counterBits` (`1 ≤ α ≤ β`), and distinct
prime 2D array dimensions `x = dimX`, `y = dimY`. -/
@[ext]
structure CountBFLayout where
  /-- Number of bits per 2D array cell (`β` / `μ` in `main.tex:65, 74`). -/
  cellBits : ℕ
  /-- Number of bits per counter (`α` in `main.tex:65, 74`). -/
  counterBits : ℕ
  /-- First 2D array dimension (`x` in `main.tex:65`). -/
  dimX : ℕ
  /-- Second 2D array dimension (`y` in `main.tex:65`). -/
  dimY : ℕ
  /-- Each counter uses at least `1` bit (`main.tex:65`). -/
  counterBits_pos : 1 ≤ counterBits
  /-- Counter width cannot exceed the enclosing cell width (`main.tex:65`). -/
  counterBits_le_cellBits : counterBits ≤ cellBits
  /-- First dimension `x` is prime (`main.tex:65, 1003`). -/
  prime_dimX : Nat.Prime dimX
  /-- Second dimension `y` is prime (`main.tex:65, 1003`). -/
  prime_dimY : Nat.Prime dimY
  /-- Dimensions `x` and `y` are distinct (`main.tex:65, 1003`). -/
  dimX_ne_dimY : dimX ≠ dimY

namespace CountBFLayout

/-- Number of counters per cell `η = ⌊β / α⌋`. -/
@[expose] def eta (L : CountBFLayout) : ℕ := countersPerCell L.cellBits L.counterBits

/-- Unused bits per cell `β mod α`. -/
@[expose] def wastedBits (L : CountBFLayout) : ℕ := wastedBitsPerCell L.cellBits L.counterBits

/-- Overflow threshold `MAX = 2 ^ α` in Algorithm 2 (`main.tex:101`). -/
@[expose] def maxCount (L : CountBFLayout) : ℕ := 2 ^ L.counterBits

/-- Maximum storable counter value `2 ^ α - 1`. -/
@[expose] def counterCap (L : CountBFLayout) : ℕ := 2 ^ L.counterBits - 1

/-- Total allocated bits `x * y * β` (`main.tex:1003`). -/
@[expose] def totalBits (L : CountBFLayout) : ℕ := L.dimX * L.dimY * L.cellBits

/-- Total number of logical counters `x * y * η`. -/
@[expose] def totalCounters (L : CountBFLayout) : ℕ := L.dimX * L.dimY * L.eta

/-- Expansion of `L.eta` as integer division `L.cellBits / L.counterBits`. -/
theorem eta_eq (L : CountBFLayout) : L.eta = L.cellBits / L.counterBits := by rfl

/-- Expansion of `L.totalBits` as `L.dimX * L.dimY * L.cellBits`. -/
theorem totalBits_eq (L : CountBFLayout) : L.totalBits = L.dimX * L.dimY * L.cellBits := by rfl

/-- Expansion of `L.totalCounters` as `L.dimX * L.dimY * L.eta`. -/
theorem totalCounters_eq (L : CountBFLayout) :
    L.totalCounters = L.dimX * L.dimY * L.eta := by rfl

/-- Row dimension `dimX` is strictly positive. -/
theorem dimX_pos (L : CountBFLayout) : 0 < L.dimX := L.prime_dimX.pos

/-- Column dimension `dimY` is strictly positive. -/
theorem dimY_pos (L : CountBFLayout) : 0 < L.dimY := L.prime_dimY.pos

/-- Every cell holds at least one counter (`1 ≤ η`). -/
theorem eta_pos (L : CountBFLayout) : 0 < L.eta :=
  Nat.div_pos L.counterBits_le_cellBits L.counterBits_pos

/-- Every valid counter slot `l < η` fits inside `L.cellBits` bits. -/
theorem slot_fit (L : CountBFLayout) (l : Fin L.eta) :
    L.counterBits * (l.val + 1) ≤ L.cellBits :=
  calc
    L.counterBits * (l.val + 1) ≤ L.counterBits * L.eta :=
      Nat.mul_le_mul_left L.counterBits l.isLt
    _ ≤ L.cellBits := Nat.mul_div_le L.cellBits L.counterBits

/-- Every `countBF` layout supports counter values at least up to `1`. -/
theorem one_le_counterCap (L : CountBFLayout) : 1 ≤ L.counterCap := by
  have h : 2 ≤ 2 ^ L.counterBits := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L.counterBits := Nat.pow_le_pow_right (by omega) L.counterBits_pos
  unfold counterCap
  omega

/-- Row index `i = h % x` (`main.tex:97, 135, 170`). -/
def rowIndex (L : CountBFLayout) (h : ℕ) : Fin L.dimX :=
  ⟨h % L.dimX, Nat.mod_lt h L.dimX_pos⟩

/-- Column index `j = h % y` (`main.tex:97, 135, 170`). -/
def colIndex (L : CountBFLayout) (h : ℕ) : Fin L.dimY :=
  ⟨h % L.dimY, Nat.mod_lt h L.dimY_pos⟩

/-- Counter slot index `l = h % η` (`main.tex:97, 135, 170`). -/
def slotIndex (L : CountBFLayout) (h : ℕ) : Fin L.eta :=
  ⟨h % L.eta, Nat.mod_lt h L.eta_pos⟩

/-- Triple counter address `(h % x, h % y, h % η)` determined by hash value `h`. -/
def addr (L : CountBFLayout) (h : ℕ) : Fin L.dimX × Fin L.dimY × Fin L.eta :=
  (L.rowIndex h, L.colIndex h, L.slotIndex h)

/-- Logical counter address type `Fin x × Fin y × Fin η`. -/
abbrev Addr (L : CountBFLayout) : Type := Fin L.dimX × Fin L.dimY × Fin L.eta

/-- Row index value is `h % L.dimX`. -/
@[simp]
theorem rowIndex_val (L : CountBFLayout) (h : ℕ) : (L.rowIndex h).val = h % L.dimX := by rfl

/-- Column index value is `h % L.dimY`. -/
@[simp]
theorem colIndex_val (L : CountBFLayout) (h : ℕ) : (L.colIndex h).val = h % L.dimY := by rfl

/-- Slot index value is `h % L.eta`. -/
@[simp]
theorem slotIndex_val (L : CountBFLayout) (h : ℕ) : (L.slotIndex h).val = h % L.eta := by rfl

/-- Components of `L.addr h`. -/
@[simp]
theorem addr_eq (L : CountBFLayout) (h : ℕ) :
    L.addr h = (L.rowIndex h, L.colIndex h, L.slotIndex h) := by rfl

end CountBFLayout

/-- A `countBF` 2-dimensional bit-packed integer array `B_{x,y}` (`main.tex:65, 74`). -/
@[ext]
structure CountBF (L : CountBFLayout) where
  /-- Packed `β`-bit integer word stored at cell `(i, j)`. -/
  cells : Fin L.dimX → Fin L.dimY → BitVec L.cellBits

namespace CountBF

variable {L : CountBFLayout}

/-- Zero-initialized `countBF` array (`main.tex:74`: "it is initialized by zero"). -/
def empty (L : CountBFLayout) : CountBF L where
  cells := fun _ _ ↦ 0

instance : Inhabited (CountBF L) := ⟨empty L⟩

/-- Extract the counter at logical address `(i, j, l)`. -/
def readCounter (B : CountBF L) (a : L.Addr) : ℕ :=
  getCounter L.cellBits L.counterBits (B.cells a.1 a.2.1) a.2.2.val

/-- Every counter in `empty L` is `0`. -/
@[simp]
theorem readCounter_empty (a : L.Addr) : (empty L).readCounter a = 0 := by
  unfold readCounter empty
  exact getCounter_zero L.cellBits L.counterBits a.2.2.val

/-- Every stored counter value is bounded above by `L.counterCap = 2 ^ α - 1`. -/
theorem readCounter_le_counterCap (B : CountBF L) (a : L.Addr) :
    B.readCounter a ≤ L.counterCap := by
  have hlt : B.readCounter a < 2 ^ L.counterBits :=
    getCounter_lt (B.cells a.1 a.2.1) (L.slot_fit a.2.2)
  unfold CountBFLayout.counterCap
  omega

/-- Update cell `(i, j)` in-place using a single-cell transform `f`. -/
private def updateCell (B : CountBF L) (i : Fin L.dimX) (j : Fin L.dimY)
    (f : BitVec L.cellBits → BitVec L.cellBits) : CountBF L where
  cells := fun i' j' ↦ if i' = i ∧ j' = j then f (B.cells i' j') else B.cells i' j'

/-- Algorithm 2 (`Increment`, `main.tex:92-111`): increment the single counter addressed by
hash value `h`, saturating on overflow (`c + 1 = 2 ^ α`). -/
def increment (B : CountBF L) (h : ℕ) : CountBF L :=
  let i := L.rowIndex h
  let j := L.colIndex h
  let l := L.slotIndex h
  B.updateCell i j fun cell ↦ incrementCell L.cellBits L.counterBits cell l.val

/-- Algorithm 4 (`Test`, `main.tex:130-146`): test whether the counter addressed by hash
value `h` is at least `1`. -/
def test (B : CountBF L) (h : ℕ) : Bool :=
  decide (1 ≤ B.readCounter (L.addr h))

/-- Repaired Algorithm 6 (`Decrement`, `main.tex:165-184`): decrement the single counter
addressed by hash value `h` if its value is at least `1` (preventing underflow). -/
def decrement (B : CountBF L) (h : ℕ) : CountBF L :=
  let i := L.rowIndex h
  let j := L.colIndex h
  let l := L.slotIndex h
  B.updateCell i j fun cell ↦ decrementCell L.cellBits L.counterBits cell l.val

/-- Literal mathematical-integer Algorithm 6 (`main.tex:165-184`) for formalization-note
analysis. -/
def decrementLiteralInt (B : CountBF L) (h : ℕ) : CountBF L :=
  let i := L.rowIndex h
  let j := L.colIndex h
  let l := L.slotIndex h
  B.updateCell i j fun cell ↦ decrementCellLiteralInt L.cellBits L.counterBits cell l.val

/-- Algorithm 1 (`Insertion`, `main.tex:78-89`): insert key `key` using `k` hash functions
`hashes : Fin k → K → ℕ` by calling `increment` sequentially for `i = 0, ..., k - 1`. -/
def insert {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) :
    CountBF L :=
  (List.finRange k).foldl (fun acc r ↦ acc.increment (hashes r key)) B

/-- Algorithm 3 (`Lookup`, `main.tex:116-128`): query key `key` using `k` hash functions by
AND-ing `test` across `i = 0, ..., k - 1` starting from `flag = true`. -/
def lookup {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) : Bool :=
  (List.finRange k).foldl (fun flag r ↦ flag && B.test (hashes r key)) true

/-- Algorithm 5 (`Delete`, `main.tex:151-162`) using repaired `decrement`: delete key `key`
by calling `decrement` sequentially for `i = 0, ..., k - 1`. -/
def delete {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) :
    CountBF L :=
  (List.finRange k).foldl (fun acc r ↦ acc.decrement (hashes r key)) B

/-- Algorithm 5 (`Delete`, `main.tex:151-162`) paired with literal integer Algorithm 6. -/
def deleteLiteralInt {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) :
    CountBF L :=
  (List.finRange k).foldl (fun acc r ↦ acc.decrementLiteralInt (hashes r key)) B

/-- Frequency-count (Count-Min Sketch) query from Section 4.2, Equation `(1)`
(`main.tex:1035-1037`): `Count(K) = min_{i=1..k} C_i`. -/
def frequencyCount {K : Type*} {k : ℕ} [NeZero k] (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun r : Fin k ↦ B.readCounter (L.addr (hashes r key))

/-- Number of hash functions in `hashes` that map `key` to counter address `a`. -/
def hashHits {K : Type*} {k : ℕ} (L : CountBFLayout) (hashes : Fin k → K → ℕ)
    (key : K) (a : L.Addr) : ℕ :=
  ((List.finRange k).filter fun r ↦ decide (L.addr (hashes r key) = a)).length

/-- Semantic specification of `increment` (Algorithm 2): increments the addressed counter
with saturation at `L.counterCap` and leaves all other counters invariant. -/
theorem readCounter_increment (B : CountBF L) (h : ℕ) (a : L.Addr) :
    (B.increment h).readCounter a =
      if a = L.addr h then min (B.readCounter a + 1) L.counterCap else B.readCounter a := by
  rcases a with ⟨i', j', l'⟩
  unfold increment updateCell readCounter
  dsimp only
  by_cases hij : i' = L.rowIndex h ∧ j' = L.colIndex h
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hl : l' = L.slotIndex h
    · subst hl
      simp only [CountBFLayout.addr_eq, ↓reduceIte]
      exact getCounter_incrementCell_same (B.cells _ _) (L.slot_fit _)
    · have hne : (L.rowIndex h, L.colIndex h, l') ≠ L.addr h := by
        intro heq
        apply hl
        simpa [CountBFLayout.addr_eq] using congrArg (fun x ↦ x.2.2) heq
      simp only [hne, ↓reduceIte]
      exact getCounter_incrementCell_ne (B.cells _ _) (L.slot_fit _) (L.slot_fit _)
        (fun hval ↦ hl (Fin.ext hval))
  · have hne : (i', j', l') ≠ L.addr h := by
      intro heq
      apply hij
      exact ⟨by simpa [CountBFLayout.addr_eq] using congrArg Prod.fst heq,
             by simpa [CountBFLayout.addr_eq] using congrArg (fun x ↦ x.2.1) heq⟩
    simp only [hij, hne, ↓reduceIte]

/-- Semantic specification of repaired `decrement` (Algorithm 6): decrements the addressed
counter (saturating at `0`) and leaves all other counters invariant. -/
theorem readCounter_decrement (B : CountBF L) (h : ℕ) (a : L.Addr) :
    (B.decrement h).readCounter a =
      if a = L.addr h then B.readCounter a - 1 else B.readCounter a := by
  rcases a with ⟨i', j', l'⟩
  unfold decrement updateCell readCounter
  dsimp only
  by_cases hij : i' = L.rowIndex h ∧ j' = L.colIndex h
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hl : l' = L.slotIndex h
    · subst hl
      simp only [CountBFLayout.addr_eq, ↓reduceIte]
      exact getCounter_decrementCell_same (B.cells _ _) (L.slot_fit _)
    · have hne : (L.rowIndex h, L.colIndex h, l') ≠ L.addr h := by
        intro heq
        apply hl
        simpa [CountBFLayout.addr_eq] using congrArg (fun x ↦ x.2.2) heq
      simp only [hne, ↓reduceIte]
      exact getCounter_decrementCell_ne (B.cells _ _) (L.slot_fit _) (L.slot_fit _)
        (fun hval ↦ hl (Fin.ext hval))
  · have hne : (i', j', l') ≠ L.addr h := by
      intro heq
      apply hij
      exact ⟨by simpa [CountBFLayout.addr_eq] using congrArg Prod.fst heq,
             by simpa [CountBFLayout.addr_eq] using congrArg (fun x ↦ x.2.1) heq⟩
    simp only [hij, hne, ↓reduceIte]

/-- Exact counter value after folding `increment` over any list of hash indices. -/
private theorem readCounter_foldl_increment {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) (rs : List (Fin k)) (B : CountBF L) (a : L.Addr) :
    (rs.foldl (fun acc r ↦ acc.increment (hashes r key)) B).readCounter a =
      min (B.readCounter a + (rs.filter fun r ↦ decide (L.addr (hashes r key) = a)).length)
        L.counterCap := by
  induction rs generalizing B with
  | nil =>
    simp only [List.foldl_nil, List.filter_nil, List.length_nil, Nat.add_zero]
    exact (Nat.min_eq_left (B.readCounter_le_counterCap a)).symm
  | cons r rs ih =>
    rw [List.foldl_cons, ih, readCounter_increment]
    by_cases heq : a = L.addr (hashes r key)
    · have hdec : decide (L.addr (hashes r key) = a) = true := decide_eq_true heq.symm
      rw [List.filter_cons, hdec]
      simp only [heq, ↓reduceIte, List.length_cons]
      omega
    · have hdec : decide (L.addr (hashes r key) = a) = false := decide_eq_false (Ne.symm heq)
      rw [List.filter_cons, hdec]
      simp only [heq, Bool.false_eq_true, ↓reduceIte]

/-- Exact counter value after folding repaired `decrement` over any list of hash indices. -/
private theorem readCounter_foldl_decrement {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K) (rs : List (Fin k)) (B : CountBF L) (a : L.Addr) :
    (rs.foldl (fun acc r ↦ acc.decrement (hashes r key)) B).readCounter a =
      B.readCounter a - (rs.filter fun r ↦ decide (L.addr (hashes r key) = a)).length := by
  induction rs generalizing B with
  | nil =>
    simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih, readCounter_decrement]
    by_cases heq : a = L.addr (hashes r key)
    · have hdec : decide (L.addr (hashes r key) = a) = true := decide_eq_true heq.symm
      rw [List.filter_cons, hdec]
      simp only [heq, ↓reduceIte, List.length_cons]
      omega
    · have hdec : decide (L.addr (hashes r key) = a) = false := decide_eq_false (Ne.symm heq)
      rw [List.filter_cons, hdec]
      simp only [heq, Bool.false_eq_true, ↓reduceIte]

/-- Semantic specification of `insert` (Algorithm 1): every counter `a` increases by
`hashHits L hashes key a`, saturating at `L.counterCap`. -/
theorem readCounter_insert {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) (a : L.Addr) :
    (B.insert hashes key).readCounter a =
      min (B.readCounter a + hashHits L hashes key a) L.counterCap :=
  readCounter_foldl_increment hashes key (List.finRange k) B a

/-- Sequential loop representation of Algorithm 1 (`Insertion`) in terms of Algorithm 2
(`Increment`). -/
theorem insert_eq_foldl_increment {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) :
    B.insert hashes key =
      (List.finRange k).foldl (fun acc r ↦ acc.increment (hashes r key)) B := by rfl

/-- Sequential loop representation of Algorithm 3 (`Lookup`) in terms of Algorithm 4 (`Test`). -/
theorem lookup_eq_foldl_test {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) :
    B.lookup hashes key =
      (List.finRange k).foldl (fun flag r ↦ flag && B.test (hashes r key)) true := by rfl

/-- Sequential loop representation of Algorithm 5 (`Delete`) in terms of repaired Algorithm 6
(`Decrement`). -/
theorem delete_eq_foldl_decrement {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) :
    B.delete hashes key =
      (List.finRange k).foldl (fun acc r ↦ acc.decrement (hashes r key)) B := by rfl

/-- Semantic specification of `delete` (Algorithm 5 with repaired Algorithm 6): every
counter `a` decreases by `hashHits L hashes key a`, saturating at `0`. -/
theorem readCounter_delete {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) (a : L.Addr) :
    (B.delete hashes key).readCounter a = B.readCounter a - hashHits L hashes key a :=
  readCounter_foldl_decrement hashes key (List.finRange k) B a

/-- `test` (Algorithm 4) returns `true` iff the addressed counter is at least `1`. -/
theorem test_eq_true_iff (B : CountBF L) (h : ℕ) :
    B.test h = true ↔ 1 ≤ B.readCounter (L.addr h) := by
  unfold test
  simp

/-- Helper characterizing the conjunction fold in `lookup`. -/
private theorem foldl_and_test {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) (rs : List (Fin k)) (init : Bool) :
    rs.foldl (fun flag r ↦ flag && B.test (hashes r key)) init = true ↔
      init = true ∧ ∀ r ∈ rs, B.test (hashes r key) = true := by
  induction rs generalizing init with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Semantic characterization of `lookup` (Algorithm 3): returns `true` iff all `k`
counters addressed by `key` are at least `1`. -/
theorem lookup_eq_true_iff {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) :
    B.lookup hashes key = true ↔ ∀ r : Fin k, 1 ≤ B.readCounter (L.addr (hashes r key)) := by
  unfold lookup
  rw [foldl_and_test]
  simp only [true_and, List.mem_finRange, forall_true_left, test_eq_true_iff]

/-- Every hash-addressed counter bounds `frequencyCount` from above. -/
theorem frequencyCount_le_readCounter {K : Type*} {k : ℕ} [NeZero k] (hashes : Fin k → K → ℕ)
    (B : CountBF L) (key : K) (r : Fin k) :
    B.frequencyCount hashes key ≤ B.readCounter (L.addr (hashes r key)) :=
  Finset.inf'_le _ (Finset.mem_univ r)

/-- Lower bound characterization of `frequencyCount`: `m ≤ frequencyCount` iff every
addressed counter is at least `m`. -/
theorem le_frequencyCount_iff {K : Type*} {k : ℕ} [NeZero k] (hashes : Fin k → K → ℕ)
    (B : CountBF L) (key : K) (m : ℕ) :
    m ≤ B.frequencyCount hashes key ↔ ∀ r : Fin k, m ≤ B.readCounter (L.addr (hashes r key)) := by
  unfold frequencyCount
  simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

/-- `lookup` (Algorithm 3) agrees with testing positivity of the Equation `(1)` frequency count. -/
theorem lookup_eq_true_iff_one_le_frequencyCount {K : Type*} {k : ℕ} [NeZero k]
    (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K) :
    B.lookup hashes key = true ↔ 1 ≤ B.frequencyCount hashes key := by
  rw [lookup_eq_true_iff, le_frequencyCount_iff]

/-- Positive hit count for any address reached by at least one hash of `key`. -/
theorem one_le_hashHits_of_eq {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (key : K)
    (r : Fin k) :
    1 ≤ hashHits L hashes key (L.addr (hashes r key)) := by
  unfold hashHits
  have hmem : r ∈ (List.finRange k).filter (fun i ↦ decide (L.addr (hashes i key) =
      L.addr (hashes r key))) := by
    simp
  exact List.length_pos_of_mem hmem

/-- `hashHits` is bounded above by the number of hash functions `k`. -/
theorem hashHits_le {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (key : K) (a : L.Addr) :
    hashHits L hashes key a ≤ k := by
  unfold hashHits
  calc
    ((List.finRange k).filter fun r ↦ decide (L.addr (hashes r key) = a)).length
      ≤ (List.finRange k).length := List.length_filter_le _ _
    _ = k := List.length_finRange

/-- `hashHits` is strictly positive iff some hash function maps `key` to `a`. -/
theorem hashHits_pos_iff {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (key : K) (a : L.Addr) :
    0 < hashHits L hashes key a ↔ ∃ r : Fin k, L.addr (hashes r key) = a := by
  unfold hashHits
  rw [List.length_pos_iff_exists_mem]
  simp

/-- `hashHits` is `0` when no hash function maps `key` to `a`. -/
theorem hashHits_eq_zero_of_forall_ne {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (key : K)
    (a : L.Addr) (hne : ∀ r : Fin k, L.addr (hashes r key) ≠ a) :
    hashHits L hashes key a = 0 := by
  by_contra h0
  have hpos : 0 < hashHits L hashes key a := Nat.pos_of_ne_zero h0
  rcases (hashHits_pos_iff hashes key a).mp hpos with ⟨r, hr⟩
  exact hne r hr

/-- `hashHits` equals `1` when a unique hash index `r₀` maps `key` to `a`. -/
theorem hashHits_eq_one_of_unique {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (key : K)
    (a : L.Addr) (r₀ : Fin k) (heq : L.addr (hashes r₀ key) = a)
    (huniq : ∀ r : Fin k, L.addr (hashes r key) = a → r = r₀) :
    hashHits L hashes key a = 1 := by
  unfold hashHits
  have hnodup : ((List.finRange k).filter fun r ↦ decide (L.addr (hashes r key) = a)).Nodup :=
    (List.nodup_finRange k).filter _
  have hsub : ((List.finRange k).filter fun r ↦ decide (L.addr (hashes r key) = a)) = [r₀] := by
    have hmem_iff : ∀ r : Fin k,
        r ∈ ((List.finRange k).filter fun i ↦ decide (L.addr (hashes i key) = a)) ↔ r = r₀ := by
      intro r
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨huniq r, fun h ↦ h ▸ heq⟩
    cases hlist : ((List.finRange k).filter fun r ↦ decide (L.addr (hashes r key) = a)) with
    | nil =>
      have := (hmem_iff r₀).mpr rfl
      rw [hlist] at this
      cases this
    | cons x xs =>
      have hx : x = r₀ := (hmem_iff x).mp (by rw [hlist]; exact List.mem_cons_self)
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := (hmem_iff y).mp (by
          rw [hlist]; exact List.mem_cons_of_mem x List.mem_cons_self)
        subst hy
        rw [hlist] at hnodup
        exact False.elim ((List.nodup_cons.mp hnodup).1 List.mem_cons_self)
  rw [hsub]
  rfl

/-- `increment` preserves every cell outside `(rowIndex h, colIndex h)` and leaves
`incrementCell` unchanged on all unused bits of every cell. -/
theorem increment_mono (B : CountBF L) (h : ℕ) (a : L.Addr) :
    B.readCounter a ≤ (B.increment h).readCounter a := by
  rw [readCounter_increment]
  split_ifs
  · exact le_min (Nat.le_succ _) (B.readCounter_le_counterCap a)
  · exact le_rfl

/-- `insert` never decreases any counter in the filter. -/
theorem insert_mono {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K)
    (a : L.Addr) :
    B.readCounter a ≤ (B.insert hashes key).readCounter a := by
  rw [readCounter_insert]
  exact le_min (Nat.le_add_right _ _) (B.readCounter_le_counterCap a)

/-- `decrement` never increases any counter in the filter. -/
theorem decrement_le (B : CountBF L) (h : ℕ) (a : L.Addr) :
    (B.decrement h).readCounter a ≤ B.readCounter a := by
  rw [readCounter_decrement]
  split_ifs
  · exact Nat.sub_le _ _
  · exact le_rfl

/-- `delete` never increases any counter in the filter. -/
theorem delete_le {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L) (key : K)
    (a : L.Addr) :
    (B.delete hashes key).readCounter a ≤ B.readCounter a := by
  rw [readCounter_delete]
  exact Nat.sub_le _ _

/-- Bitwise counter preservation when all unused cell bits stay zero: two `CountBF` grids with
zero unused bits and identical counter values are equal. -/
theorem eq_of_readCounter_eq {B₁ B₂ : CountBF L}
    (hcnt : ∀ a : L.Addr, B₁.readCounter a = B₂.readCounter a)
    (hhi : ∀ (i : Fin L.dimX) (j : Fin L.dimY) (b : ℕ),
      L.counterBits * L.eta ≤ b → (B₁.cells i j).getLsbD b = (B₂.cells i j).getLsbD b) :
    B₁ = B₂ := by
  ext i j b hb
  rw [← BitVec.getLsbD_eq_getElem hb, ← BitVec.getLsbD_eq_getElem hb]
  by_cases hge : L.counterBits * L.eta ≤ b
  · exact hhi i j b hge
  · have hb' : b < L.counterBits * L.eta := Nat.lt_of_not_ge hge
    have hα : 0 < L.counterBits := L.counterBits_pos
    let l : Fin L.eta := ⟨b / L.counterBits, (Nat.div_lt_iff_lt_mul hα).mpr (by
      rw [Nat.mul_comm]; exact hb')⟩
    let r : ℕ := b % L.counterBits
    have hr : r < L.counterBits := Nat.mod_lt b hα
    have hb_eq : L.counterBits * l.val + r = b := Nat.div_add_mod b L.counterBits
    have hEq := congrArg (fun n ↦ n.testBit r) (hcnt (i, j, l))
    unfold readCounter getCounter at hEq
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat,
      getLsbD_extract_shift _ (L.slot_fit l), getLsbD_extract_shift _ (L.slot_fit l)] at hEq
    simpa [hr, hb_eq] using hEq

/-- Unused bits of every cell remain `false` after `increment`. -/
theorem getLsbD_increment_unused (B : CountBF L) (h : ℕ) (i : Fin L.dimX) (j : Fin L.dimY)
    (b : ℕ) (hb : L.counterBits * L.eta ≤ b) :
    ((B.increment h).cells i j).getLsbD b = (B.cells i j).getLsbD b := by
  unfold increment updateCell incrementCell
  dsimp only
  split_ifs with hij hmax
  · rfl
  · have hlt : getCounter L.cellBits L.counterBits (B.cells i j) (L.slotIndex h).val <
        2 ^ L.counterBits := getCounter_lt (B.cells i j) (L.slot_fit _)
    exact getLsbD_writeCounter_unused (B.cells i j) (L.slotIndex h).isLt (by omega) hb
  · rfl

/-- Unused bits of every cell remain `false` after repaired `decrement`. -/
theorem getLsbD_decrement_unused (B : CountBF L) (h : ℕ) (i : Fin L.dimX) (j : Fin L.dimY)
    (b : ℕ) (hb : L.counterBits * L.eta ≤ b) :
    ((B.decrement h).cells i j).getLsbD b = (B.cells i j).getLsbD b := by
  unfold decrement updateCell decrementCell
  dsimp only
  split_ifs with hij hzero
  · rfl
  · have hlt : getCounter L.cellBits L.counterBits (B.cells i j) (L.slotIndex h).val <
        2 ^ L.counterBits := getCounter_lt (B.cells i j) (L.slot_fit _)
    exact getLsbD_writeCounter_unused (B.cells i j) (L.slotIndex h).isLt (by omega) hb
  · rfl

/-- Unused bits of every cell remain unchanged after `insert`. -/
theorem getLsbD_insert_unused {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) (i : Fin L.dimX) (j : Fin L.dimY) (b : ℕ) (hb : L.counterBits * L.eta ≤ b) :
    ((B.insert hashes key).cells i j).getLsbD b = (B.cells i j).getLsbD b := by
  unfold insert
  suffices ∀ (rs : List (Fin k)) (acc : CountBF L),
      ((rs.foldl (fun s r ↦ s.increment (hashes r key)) acc).cells i j).getLsbD b =
        (acc.cells i j).getLsbD b from this (List.finRange k) B
  intro rs
  induction rs with
  | nil => intro acc; rfl
  | cons r rs ih =>
    intro acc
    rw [List.foldl_cons, ih, getLsbD_increment_unused acc (hashes r key) i j b hb]

/-- Unused bits of every cell remain unchanged after `delete`. -/
theorem getLsbD_delete_unused {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K) (i : Fin L.dimX) (j : Fin L.dimY) (b : ℕ) (hb : L.counterBits * L.eta ≤ b) :
    ((B.delete hashes key).cells i j).getLsbD b = (B.cells i j).getLsbD b := by
  unfold delete
  suffices ∀ (rs : List (Fin k)) (acc : CountBF L),
      ((rs.foldl (fun s r ↦ s.decrement (hashes r key)) acc).cells i j).getLsbD b =
        (acc.cells i j).getLsbD b from this (List.finRange k) B
  intro rs
  induction rs with
  | nil => intro acc; rfl
  | cons r rs ih =>
    intro acc
    rw [List.foldl_cons, ih, getLsbD_decrement_unused acc (hashes r key) i j b hb]

/-- Exact round-trip cancellation: inserting and then deleting `key` restores the exact
bit-packed filter `B` whenever no counter hit by `key` overflows. -/
theorem delete_insert_cancel {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ) (B : CountBF L)
    (key : K)
    (hno : ∀ a : L.Addr, B.readCounter a + hashHits L hashes key a ≤ L.counterCap) :
    (B.insert hashes key).delete hashes key = B := by
  apply eq_of_readCounter_eq
  · intro a
    rw [readCounter_delete, readCounter_insert, Nat.min_eq_left (hno a), Nat.add_sub_cancel]
  · intro i j b hb
    rw [getLsbD_delete_unused, getLsbD_insert_unused] <;> exact hb

/-- Literal integer `decrementLiteralInt` does not alter `B` whenever the addressed counter is
at most `1` (`main.tex:173-177`). -/
theorem decrementLiteralInt_of_le_one (B : CountBF L) (h : ℕ)
    (hle : B.readCounter (L.addr h) ≤ 1) :
    B.decrementLiteralInt h = B := by
  ext i j
  unfold decrementLiteralInt updateCell decrementCellLiteralInt readCounter at *
  simp only [CountBFLayout.addr_eq, CountBFLayout.slotIndex_val] at hle ⊢
  split_ifs with hij hlt
  · rfl
  · rcases hij with ⟨rfl, rfl⟩
    omega
  · rfl

/-- Literal integer `decrementLiteralInt` leaves a counter of value `1` equal to `1`. -/
theorem readCounter_decrementLiteralInt_of_eq_one (B : CountBF L) (h : ℕ)
    (hone : B.readCounter (L.addr h) = 1) :
    (B.decrementLiteralInt h).readCounter (L.addr h) = 1 := by
  rw [decrementLiteralInt_of_le_one B h (le_of_eq hone), hone]

/-- Literal integer `deleteLiteralInt` leaves `B` completely unchanged whenever every counter
addressed by `key` is at most `1`. -/
theorem deleteLiteralInt_eq_self_of_le_one {K : Type*} {k : ℕ} (hashes : Fin k → K → ℕ)
    (B : CountBF L) (key : K)
    (hle : ∀ r : Fin k, B.readCounter (L.addr (hashes r key)) ≤ 1) :
    B.deleteLiteralInt hashes key = B := by
  unfold deleteLiteralInt
  suffices ∀ (rs : List (Fin k)),
      (∀ r ∈ rs, B.readCounter (L.addr (hashes r key)) ≤ 1) →
      rs.foldl (fun acc r ↦ acc.decrementLiteralInt (hashes r key)) B = B from
    this (List.finRange k) (fun r _ ↦ hle r)
  intro rs hrs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, decrementLiteralInt_of_le_one B (hashes r key)
      (hrs r List.mem_cons_self)]
    exact ih (fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr'))

/-- Concrete unsigned wrap-around witness for literal Algorithm 6 (`main.tex:173-180`):
on a zero 64-bit cell with 8-bit counters, `decrementCellLiteralUnsigned 64 8 0 0` wraps
`0 - 1` to `2^64 - 1`, bypasses `< 1`, and corrupts adjacent counter slot `1` from `0` to `255`. -/
theorem getCounter_decrementCellLiteralUnsigned_64_8_zero :
    getCounter 64 8 (decrementCellLiteralUnsigned 64 8 0 0) 1 = 255 := by
  unfold getCounter decrementCellLiteralUnsigned extractMask resetMask
  decide

/-- Concrete shift-formula discrepancy witness (`main.tex:68`): for 64-bit cells and 7-bit
counters (`η = 9`), storing value `15` in slot `l = 2` is recovered as `15` by `getCounter`
(`>> (α * l) = >> 14`), whereas `getCounterProseShift` (`>> (η * l) = >> 18`) drops the
lower `4` bits and returns `0`. -/
theorem getCounterProseShift_64_7_2_val15 :
    getCounter 64 7 (writeCounter 64 7 0 2 15) 2 = 15 ∧
    getCounterProseShift 64 7 (writeCounter 64 7 0 2 15) 2 = 0 := by
  unfold getCounter getCounterProseShift writeCounter extractMask resetMask countersPerCell
  decide

end CountBF

end Papers.arxiv_2106_04364
